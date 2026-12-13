// Exact finite checks for Sections 4, 7 and 8. No external packages.
// Run with node check.js, or in any modern JavaScript runtime with BigInt.
function check(condition, label) {
  if (!condition) throw new Error(label)
}
function abs(n) { return n < 0n ? -n : n }
function gcd(a,b) {
  a = abs(a)
  b = abs(b)
  while (b) [a,b] = [b,a%b]
  return a
}
function rat(n,d=1n) {
  check(d !== 0n, "zero denominator")
  const g = gcd(n,d) * (d < 0n ? -1n : 1n)
  return [n/g,d/g]
}
function add([a,b],[c,d]) { return rat(a*d+b*c,b*d) }
function sub(x,[a,b]) { return add(x,[-a,b]) }
function mul([a,b],[c,d]) { return rat(a*c,b*d) }
function div(x,[c,d]) { return mul(x,[d,c]) }
function sq(x) { return mul(x,x) }
function eq([a,b],[c,d]) { return a===c && b===d }
function sqrtInteger(n) {
  check(n>=0n, "negative radicand")
  if (n<2n) return n
  let x=1n << BigInt(Math.ceil(n.toString(2).length/2))
  for (;;) {
    const y=(x+n/x)/2n
    if (y>=x) { check(x*x===n,"nonsquare"); return x }
    x=y
  }
}
function sqrtRat([a,b]) { return rat(sqrtInteger(a),sqrtInteger(b)) }
function onCurve([x,y]) {
  check(eq(sq(y),mul(x,mul(add(x,rat(81n)),add(x,rat(25n))))),"off elliptic curve")
}
function plus(P,Q) {
  if (!P) return Q
  if (!Q) return P
  const [x,y]=P, [u,v]=Q
  if (eq(x,u) && eq(add(y,v),rat(0n))) return null
  const slope = eq(x,u)
      ? div(add(add(mul(rat(3n),sq(x)),mul(rat(212n),x)),rat(2025n)),mul(rat(2n),y))
      : div(sub(v,y),sub(u,x))
  const X = sub(sub(sub(sq(slope),rat(106n)),x),u)
  const Y = sub(mul(slope,sub(x,X)),y)
  onCurve([X,Y])
  return [X,Y]
}
function sample() {
  const P=[rat(144n),rat(2340n)]
  onCurve(P)
  const two=plus(P,P)
  check(eq(two[0],sq(rat(2079n,520n))),"doubling")
  check(add(mul(rat(9n),two[0]),rat(318n))[1]!==1n,"integrality obstruction")
  const S=[9n,-9n,5n,-5n].map(h=>[rat(0n),rat(h)])
  let Q=null
  for (let k=1; k<=8; k++) {
    Q=plus(Q,two)
    const t=sqrtRat(Q[0])
    check(!S.some(([x])=>eq(x,t)),"repeated abscissa")
    S.push([t,rat(0n)])
  }
  return S
}
function distance2([x,y],[u,v]) { return add(sq(sub(x,u)),sq(sub(y,v))) }
function allDistances(S) {
  let count=0
  for (let i=0; i<S.length; ++i) for (let j=0; j<i; ++j) {
    const d=sqrtRat(distance2(S[i],S[j]))
    check(d[0]>0n,"coincident points")
    ++count
  }
  return count
}
function main() {
  // For d=2 there are nine possible fibers and 3^9 count profiles.
  let survivors=0
  for (let code=0; code<3**9; ++code) {
    let k=0, loss=0, unmatched=0
    for (let i=0,t=code; i<9; ++i,t=Math.floor(t/3)) {
      const b=t%3
      k+=b
      loss+=b*(b-1)
      if (b===1) ++unmatched
    }
    if (k>=10 && loss<=2 && unmatched<=4) ++survivors
  }
  check(survivors===0,"degree-two profiles")
  // Nine times the excess in (3) at d=3, and its forward difference.
  // The forward difference 14d-2 is increasing.
  check(7*3**2-9*3-18>0 && 14*3-2>0,"quadratic inequality")
  const S=sample(), center=S[2]
  const I=S.map(p=>{
    if (p===center) return center // Replace the old center by the image of infinity.
    const r=distance2(p,center)
    return [div(p[0],r),add(rat(5n),div(sub(p[1],rat(5n)),r))]
  })
  const circle=[rat(0n),rat(49n,10n)]
  check(S.filter(p=>p[1][0]!==0n).length===4,"line exceptions")
  check(I.filter(p=>!eq(distance2(p,circle),rat(1n,100n))).length===3,"circle exceptions")
  return [
    "Degree-two branch profiles checked: 19683. Survivors: "+survivors+".",
    "Higher-degree quadratic and forward difference: positive from degree three.",
    "Elliptic curve, duplication and nonintegral short-model coordinate: passed.",
    "Line sample: "+S.length+" points, "+allDistances(S)+" rational distances, 4 exceptions.",
    "Circle sample: "+I.length+" points, "+allDistances(I)+" rational distances, 3 exceptions."
  ].join("\n")
}
console.log(main())
