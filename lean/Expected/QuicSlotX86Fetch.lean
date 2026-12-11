import Expected.QuicSlotX86

namespace Quic.Slot.X86_64

open X86

abbrev Observation := Word × Option (Word × Nat) × Option (Word × Nat)

def observe (s : Cpu) (i : Instr) : Observation :=
  let next := s.rip + BitVec.ofNat 64 i.len
  let read width (ea : Ea) := some (ea.addr s next, Size.bytes width)
  (s.rip,
    match i.op with
    | .mov width _ (.mem ea) => read width ea
    | .bin _ width _ (.mem ea) => read width ea
    | .bin .cmp width (.mem ea) _ => read width ea
    | .imulr width _ (.mem ea) _ => read width ea
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov width (.mem ea) _ => read width ea
    | _ => none)

inductive Fetched (base : Word) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {instruction : Instr} {events : List Observation}
      (running : s.ms = none) (loaded : fetch base s = some instruction)
      (tail : Fetched base (step instruction s) events t) :
      Fetched base s (observe s instruction :: events) t

def HasImage (base : Word) (m : Mem) : Prop :=
  memoryImage base m = Registered.image .linuxX86

def PreservedImageExpected : Prop :=
  ∀ base m output value, HasImage base m →
    (∀ i j, i < 45 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) →
    HasImage base (m.writeSize .q output value)

end Quic.Slot.X86_64
