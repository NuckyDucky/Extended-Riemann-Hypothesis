/** Browser evaluation of the exact Stirling-remainder identity in StirlingCorrection.lean. */
export function logFactorial(n) {
 if(!Number.isInteger(n)||n<1)throw new RangeError('n must be a positive integer');
 let sum=0;for(let j=2;j<=n;j++)sum+=Math.log(j);
 return sum;
}
export function leadingStirlingLog(n) {
 if(!Number.isInteger(n)||n<1)throw new RangeError('n must be a positive integer');
 return .5*Math.log(2*Math.PI*n)+n*(Math.log(n)-1);
}
export const exactLogRemainder=n=>logFactorial(n)-leadingStirlingLog(n);
export const firstOrder=n=>1/(12*n);
/** I(x) = integral_0^∞ exp(-u) tanh(u/(4x))/u du, u=xt.
 * Simpson quadrature on [0,36] (numerical approximation, not an interval certificate).
 */
export function laplaceNumerical(x) {
 if(!(x>0))throw new RangeError('x must be positive');
 const steps=240,upper=36,h=upper/steps;
 function f(u){return u===0?1/(4*x):Math.exp(-u)*Math.tanh(u/(4*x))/u;}
 let sum=f(0)+f(upper);
 for(let j=1;j<steps;j++)sum+=(j%2?4:2)*f(j*h);
 return sum*h/3;
}
/** ρ_n = Σ_{k≥0}2^(-k) I(2^k*n)/4.
 * Bounds only the omitted dyadic-series tail, NOT floating-point quadrature.
 */
export function dyadicRemainder(n,terms=15) {
 if(!Number.isInteger(n)||n<1||!Number.isInteger(terms)||terms<1||terms>30)throw new RangeError('invalid n or terms');
 let value=0;
 for(let k=0;k<terms;k++)value+=Math.pow(.5,k)*laplaceNumerical(Math.pow(2,k)*n)/4;
 return {value,tailUpperBound:Math.pow(.25,terms)/(12*n),terms};
}