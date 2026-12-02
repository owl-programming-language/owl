import { checkProgram, type CheckedProgram } from "./check.mts";
import { compileCheckedProgram } from "./codegen.mts";
import { OwlError } from "./errors.mts";
import { parseProgram } from "./parser.mts";
import type { HooModule, InferTypes, OwlProof } from "./ts_types.mts";

export { OwlError, type HooModule, type InferTypes, type OwlProof };

export function inspectHoo(code: string): CheckedProgram {
  const decls = parseProgram(code);
  return checkProgram(decls, code);
}

export function hoo<const Code extends string>(code: Code): HooModule<Code> {
  const checked = inspectHoo(code);
  return compileCheckedProgram(checked) as HooModule<Code>;
}
