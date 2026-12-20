// All integer solutions, including signs. Completing the square gives
// (2ax + y)² + 23y² = 4an for a in {1, 2}.
function count(n, a) {
  let total = 0
  for (let y = -Math.floor(Math.sqrt(4*a*n/23)); 23*y*y <= 4*a*n; y++) {
    const delta = 4*a*n - 23*y*y
    const u = Math.round(Math.sqrt(delta))
    if (u*u !== delta) continue
    if ((u-y) % (2*a) === 0) total++
    if (u && (-u-y) % (2*a) === 0) total++
  }
  return total
}

export const levels = Array.from({length: 9}, (_, k) => {
  const n = 59 * 2**k
  const A = count(n, 1), B = count(n, 2)
  return { n, A, B, D: A-B }
})

const radius = 8 / Math.sqrt(3)
export const measured = levels.slice(0, 7).map((_, k) => [
  levels[k+2].D / radius,
  (levels[k].D - levels[k+1].D) / (Math.sqrt(3)*radius)
])

// On the j,k plane, conjugation by cos(h) + i sin(h) is rotation by 2h.
// The integer steps are measured. The continuous turns interpolate them.
export function turn(t, color) {
  const [a,b] = measured[color]
  const h = -Math.PI*t/3, c = Math.cos(h), s = Math.sin(h)
  const x = a*c - b*s, y = b*c + a*s
  return [c*x - s*y, s*x + c*y]
}
