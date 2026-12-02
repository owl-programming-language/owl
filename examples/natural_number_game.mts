import { MyNat, add, mul, one, pow, two, __owlMeta } from "./natural_number_game.hoo";

function fromJsNumber(n: number): MyNat {
  let acc: MyNat = MyNat.Zero;
  for (let i = 0; i < n; i++) {
    acc = MyNat.Succ(acc);
  }
  return acc;
}

function toJsNumber(n: MyNat): number {
  let cur = n;
  let count = 0;
  while (cur.tag === "Succ") {
    count += 1;
    cur = cur.pred;
  }
  return count;
}

const three = fromJsNumber(3);
const sum = add(two(), three);
const sq = pow(sum, two());
const rhs = add(add(pow(two(), two()), pow(three, two())), mul(two(), mul(two(), three)));

console.log("=== Owl Peano Natural Number Game (Worlds 1-8) ===");
console.log(`Verified laws: ${__owlMeta.checked.laws.length}`);
console.log(`(2 + 3)^2 via pow(add(two(), three), two()) = ${toJsNumber(sq)}`);
console.log(`2^2 + 3^2 + 2*(2*3) = ${toJsNumber(rhs)}`);
