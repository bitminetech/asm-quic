import Expected.QuicSlotX86Fetch
import Expected.QuicSlotArithmetic

namespace Quic.Slot.X86_64

open X86

def handle (s : Cpu) := s.mem.readSize .q s.regs.rcx
def count (s : Cpu) := s.mem.readSize .q s.regs.rsi
def stride (s : Cpu) := s.mem.readSize .q s.regs.rdx
def table (s : Cpu) := s.mem.readSize .q s.regs.rdi
def slot (s : Cpu) := candidate (table s) (stride s) (handle s)
def candidateAddr (s : Cpu) := s.regs.r8 + slot s

def project (s : Cpu) (off : Word) : Header :=
  let addr := s.regs.r8 + off
  ⟨(s.mem.readSize .d addr).setWidth 32, (s.mem.readSize .d (addr + 4)).setWidth 32⟩

def desired (s : Cpu) := result (table s) (count s) (stride s) (handle s) (project s)
def InRange (s : Cpu) : Prop := index (handle s) < (count s).toNat
def Current (s : Cpu) : Prop := (project s (slot s)).generation = generation (handle s)
def Vacant (s : Cpu) : Prop := (project s (slot s)).inUse = 0

instance (s : Cpu) : Decidable (InRange s) := inferInstanceAs (Decidable (_ < _))
instance (s : Cpu) : Decidable (Current s) := inferInstanceAs (Decidable (_ = _))
instance (s : Cpu) : Decidable (Vacant s) := inferInstanceAs (Decidable (_ = _))

structure Entry (base : Word) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  loaded : HasImage base s.mem
  rejectedTarget : canonical (base + 37) = true
  acceptedTarget : canonical (base + 39) = true
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  outputCode : ∀ i j, i < 45 → j < 8 →
    base + BitVec.ofNat 64 i ≠ s.regs.r9 + BitVec.ofNat 64 j
  outputStack : ∀ i j, i < 8 → j < 8 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.r9 + BitVec.ofNat 64 j

def executionPath (s : Cpu) : List Nat :=
  [0,3,5,8] ++
  (if InRange s then
    [10,14,17,21,25,28] ++
    (if Current s then [30,35] ++ (if Vacant s then [37] else []) else [37])
  else [37]) ++ [39,42,44]

def expectedObservation (base : Word) (s : Cpu) (i : Nat) : Observation :=
  (base + BitVec.ofNat 64 i,
    match i with
    | 0 => some (s.regs.rcx, 8)
    | 5 => some (s.regs.rsi, 8)
    | 10 => some (s.regs.rdx, 8)
    | 14 => some (s.regs.rdi, 8)
    | 25 => some (candidateAddr s, 4)
    | 30 => some (candidateAddr s + 4, 4)
    | 44 => some (s.regs.rsp, 8)
    | _ => none,
    if i = 39 then some (s.regs.r9, 8) else none)

def expectedTrace (base : Word) (s : Cpu) : List Observation :=
  (executionPath s).map (expectedObservation base s)

def ReturnEffects (s t : Cpu) : Prop :=
  t.mem = s.mem.writeSize .q s.regs.r9 (desired s) ∧
  t.regs.rax = 0 ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  t.ms = none ∧
  ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .r10 → r ≠ .rsp → t.regs.get r = s.regs.get r

def Complete (base : Word) (s : Cpu) (trace : List Observation) (t : Cpu) : Prop :=
  trace.length = (executionPath s).length ∧ Fetched base s trace t

def CompleteExpected : Prop := ∀ base s, Entry base s →
  (∃ t, Complete base s (expectedTrace base s) t) ∧
  ∀ trace t, Complete base s trace t → trace = expectedTrace base s ∧ ReturnEffects s t

def RunExpected : Prop := ∀ base s, Entry base s →
  ∃ t, Fetched base s (expectedTrace base s) t ∧ ReturnEffects s t

end Quic.Slot.X86_64
