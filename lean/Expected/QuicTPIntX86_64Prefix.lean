import Expected.QuicTPIntX86_64Fetch

namespace Quic.TPInt.X86_64

open X86

def address (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 offset

def stackBase (s : Cpu) : Val := s.regs.rsp - 160

def widthBase (base : Val) : Val := base - 0x52e0

def apart (a : Val) (k : Nat) (b : Val) (n : Nat) : Prop :=
  ∀ i < k, ∀ j < n, address a i ≠ address b j

inductive Fetched (base : Val) : Cpu → List Val → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {op : Instr} {pcs : List Val} (live : s.ms = none)
      (fetches : fetch base s = some (.instruction op)) (tail : Fetched base (step op s) pcs t) :
      Fetched base s (s.rip :: pcs) t

def preserved : List GPR := [.rbx, .rbp, .r12, .r13, .r14, .r15]

def saves (s : Cpu) : List (Val × Val) :=
  (preserved.zipIdx.map fun (g, i) => (s.regs.rsp - BitVec.ofNat 64 (8*(i+1)), s.regs.get g))

def writeWords (m : Mem) (xs : List (Val × Val)) : Mem :=
  xs.foldl (fun t (a, v) => t.writeSize .q a v) m

structure PrefixEntry (base : Val) (s : Cpu) : Prop where
  image : memoryImage base s.mem = bytes
  initialPC : s.rip = base
  live : s.ms = none
  widthTarget : canonical (widthBase base) = true
  codeStack : apart base 318 (stackBase s) 160
  idStack : apart s.regs.rdi 8 (stackBase s) 160
  valueStack : apart s.regs.rsi 8 (stackBase s) 160
  capacityStack : apart s.regs.rdx 8 (stackBase s) 160

def prefixPCs (base : Val) : List Val :=
  [0,1,2,4,6,8,10,14,17,20,23,26,29,34].map (address base)

def PrefixExpected : Prop :=
  ∀ base s, PrefixEntry base s →
    ∃ t, Fetched base s (prefixPCs base) t ∧
      t.rip = widthBase base ∧ t.ms = none ∧
      t.mem = (writeWords s.mem (saves s)).writeSize .q (stackBase s) (address base 39) ∧
      t.regs.rsp = stackBase s ∧ t.regs.rdi = s.regs.rsi ∧
      t.regs.rsi = stackBase s + 64 ∧
      t.regs.r12 = s.mem.readSize .q s.regs.rsi ∧
      t.regs.r13 = s.mem.readSize .q s.regs.rdi ∧
      t.regs.r14 = s.mem.readSize .q s.regs.rdx ∧
      t.regs.r15 = s.regs.rcx ∧ t.flags.df = s.flags.df

end Quic.TPInt.X86_64
