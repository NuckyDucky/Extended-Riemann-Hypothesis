"""Prepare the proof of the ordinary and weighted volume equivalence from pinned sources."""
import re, sys, hashlib
from pathlib import Path
from CheckSource import check
root = Path(__file__).resolve().parent.parent
inputs = {
    'Baker/PrimeBaker30.lean':'43724d801aa6dca96bbe8a08ae2956365c4f57dbe39f4e8bec518c29e4981b4c',
    'Volume/Weighted.lean':'730109e202a09cc78c87ca0c16436d107f9ffa70aa30f45dd2b2fea0de078d6a',
    'Volume/Supplement.lean':'79d6eb2d1a9cd932874c0c76ae00fb843bc1636155422bb9451ad6f38c5c4b60',
    'Volume/BakerTransfer30.lean':'f7f29b1cd969ed19b6da0b6f937341474c16630f07f9e8817417207a02c1db7c'
}
final = """
/- Theorem 14.1. The proof of the auxiliary theorem on logarithms
is included above. The inputs here are only the integer endpoints
and the allowed values of the two functions on the active primes. -/
namespace Orb30
open Weighted

theorem volume_identification {a d : ℕ} (ha : 2 ≤ a) (had : a < d) {m n : ℕ → ℤ}
    (hm : ∀ p ∈ primes a d, mark (m p)) (hn : ∀ p ∈ primes a d, mark (n p)) :
    (U a d m = U a d n ↔ UW a d m = UW a d n) ∧
    (UW a d m = UW a d n ↔ ∀ p : ℕ, p.Prime → p ≠ 23 → a < 2*p → p < d → m p = n p) :=
  BakerTransfer.identify14 Matveev.Baker.baker ha had hm hn

theorem ordinary_iff {a d : ℕ} (ha : 2 ≤ a) (had : a < d) {m n : ℕ → ℤ}
    (hm : ∀ p ∈ primes a d, mark (m p)) (hn : ∀ p ∈ primes a d, mark (n p)) :
    U a d m = U a d n ↔ ∀ p : ℕ, p.Prime → p ≠ 23 → a < 2*p → p < d → m p = n p := by
  obtain ⟨first,second⟩ := volume_identification ha had hm hn
  exact first.trans second
end Orb30
#print axioms Orb30.volume_identification
#print axioms Orb30.ordinary_iff
"""

def generate():
    check()
    imports, chunks = {}, []
    def imp(m):
        name = m.group(1)
        if name.startswith("Mathlib."):
            imports[name] = None
        else:
            assert name in ('Weighted','Supplement'), name
        return ''
    for n,sha in inputs.items():
        p = root / n
        assert hashlib.sha256(p.read_bytes()).hexdigest() == sha,n
        s = p.read_text(encoding='utf-8-sig')
        s = re.sub(r'^import (\S+)[ \t]*$',imp,s,flags=re.M)
        chunks.append('/- Source '+n+' -/\n'+s.strip()+'\n')
    return '\n'.join('import '+x for x in imports)+'\n\n'+'\n'.join(chunks)+final

if __name__ == '__main__':
    candidate = generate()
    target = root / 'Baker' / 'VolumeComplete30.lean'
    if '--create' in sys.argv:
        with target.open('x',encoding='utf-8',newline='\n') as f:
            f.write(candidate)
    assert target.read_text(encoding='utf-8') == candidate
    print('Combined source verified.', hashlib.sha256(target.read_bytes()).hexdigest())
