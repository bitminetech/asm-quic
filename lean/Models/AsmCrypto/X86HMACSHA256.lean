import Models.AsmCrypto.HMACSHA256Fetch
import Models.AsmCrypto.HKDFSHA256Image
import Models.AsmCrypto.X86Execution

namespace Crypto.HMACSHA256.X86_64
open X86 Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)

/-- Extend the scalar SHA-256 decoder with the exact direct-call, branch and
repeat-prefix forms used by the linked HMAC routines. -/
def decodeAt (routine : Routine) (offset : Nat) : Option Instr := do
  let opcode ← routine.readLittle offset 1
  let leading := (routine.readLittle offset 2).getD 0
  if leading == 0x870f || leading == 0x830f then
    let displacement ← routine.readLittle (offset + 2) 4
    let condition := if leading == 0x870f then Cc.a else .ae
    return ⟨.jcc condition ((BitVec.ofNat 32 displacement).signExtend 64), 6⟩
  if routine.readLittle offset 4 == some 0x183c8844 then
    return ⟨.mov .b (.mem { base := some .rax, index := some .rbx }) (.reg .r15), 4⟩
  if routine.readLittle offset 4 == some 0xc8470f48 then
    return ⟨.cmov .a .q .rcx (.reg .rax), 4⟩
  if routine.readLittle offset 5 == some 0x60244c2b48 then
    return ⟨.bin .sub .q (.reg .rcx) (.mem { base := some .rsp, disp := 96#64 }), 5⟩
  match opcode with
  | 0xe8 =>
    let disp ← routine.readLittle (offset + 1) 4
    return ⟨.call (.rel ((BitVec.ofNat 32 disp).signExtend 64)), 5⟩
  | 0x77 =>
    let disp ← routine.readLittle (offset + 1) 1
    return ⟨.jcc .a ((BitVec.ofNat 8 disp).signExtend 64), 2⟩
  | 0xf3 =>
    if routine.readLittle (offset + 1) 1 = some 0xa4 then
      return ⟨.repstrop .rep .movs .b, 2⟩
    else
      guard (routine.readLittle (offset + 1) 2 == some 0xab48)
      return ⟨.repstrop .rep .stos .q, 3⟩
  | 0x0f =>
    if routine.readLittle (offset + 1) 1 = some 0x82 then
      let disp ← routine.readLittle (offset + 2) 4
      return ⟨.jcc .b ((BitVec.ofNat 32 disp).signExtend 64), 6⟩
    else Crypto.X86_64.decodeAt routine.image offset
  | _ => Crypto.X86_64.decodeAt routine.image offset

def routineAddress (base : Val) (routine : Routine) : Val := base + BitVec.ofInt 64 routine.offset
def shaAddress (base : Val) : Val := base + BitVec.ofInt 64 sha256Offset

def localAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .call (.rel _) => some [⟨true, s.regs.get .rsp - 8#64, 8⟩]
  | .repstrop .rep .movs .b => some (if s.regs.get .rcx = 0#64 then [] else
      [⟨false, s.regs.get .rsi, 1⟩, ⟨true, s.regs.get .rdi, 1⟩])
  | .repstrop .rep .stos .q => some (if s.regs.get .rcx = 0#64 then [] else
      [⟨true, s.regs.get .rdi, 8⟩])
  | .cmov _ _ _ (.reg _) => some []
  | _ => dataAccesses i s

def localBodies : List Routine :=
  [entry, key, finish, Crypto.HKDFSHA256.X86_64.extract, Crypto.HKDFSHA256.X86_64.expand]

end Crypto.HMACSHA256.X86_64
