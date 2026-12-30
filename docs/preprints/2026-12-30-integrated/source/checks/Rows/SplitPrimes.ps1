# PowerShell 7. The only output is an ordered sequence of little-endian 32-bit primes.
param([Parameter(Mandatory)][ValidateRange(1000,1150000000)][int] $Limit,
      [ValidateRange(24,1150000000)][int] $First = 24)
$ErrorActionPreference = 'Stop'
Add-Type -TypeDefinition @"
using System;
using System.IO;
public static class CubicPrimeList {
    // Binary exponentiation of T modulo (p, T^3-T-1).
    // Each temporary is below 6*p^2, well inside signed Int64 here.
    static bool Split(int p) {
        long a=1, b=0, c=0;
        int bit=1;
        while (bit <= p/2) bit <<= 1;
        for (; bit>0; bit >>= 1) {
            long bc=2*b*c, cc=c*c;
            long u=(a*a+bc)%p, v=(2*a*b+bc+cc)%p, w=(b*b+2*a*c+cc)%p;
            if ((p & bit)==0) {a=u; b=v; c=w;}
            else {a=w; b=(u+w)%p; c=v;}
        }
        return a==0 && b==1 && c==0;
    }
    public static void WriteList(int cap, int first) {
        int top=(int)Math.Sqrt(cap);
        bool[] composite=new bool[top+1];
        for(int p=2;p*p<=top;p++) if(!composite[p])
            for(int j=p*p;j<=top;j+=p) composite[j]=true;
        const int block=1<<20;
        using(var stream=new BinaryWriter(new BufferedStream(Console.OpenStandardOutput(),65536))) {
            for(int lo=first;lo<=cap;lo+=block) {
                int hi=Math.Min(cap+1,lo+block);
                bool[] omit=new bool[hi-lo];
                for(int p=2;p*p<hi;p++) if(!composite[p]) {
                    int start=Math.Max(p*p, ((lo+p-1)/p)*p);
                    for(int k=start;k<hi;k+=p) omit[k-lo]=true;
                }
                for(int n=lo;n<hi;n++) if(!omit[n-lo] && Split(n)) stream.Write(n);
            }
        }
    }
}
"@
[CubicPrimeList]::WriteList($Limit,$First)
