import Expected.QuicRangeRemoveRISCV64Call

noncomputable section
namespace Quic.RangeRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

inductive Access where
  | read (addr : Address)
  | write (addr : Address)
  deriving DecidableEq

structure Event where
  pc : Address
  data : Option Access
  deriving DecidableEq

def event (c : RunContext) (off : Nat) (data : Option Access := none) : Event :=
  ⟨c.addr off, data⟩

def observe (c : RunContext) (s : RAMMachine) (off : Nat) : Event :=
  event c off (match off with
    | 0 => (s.regs.get? .x10).map fun a => .read (a+72)
    | 2 => (s.regs.get? .x11).map .read
    | 32 => (s.regs.get? .x15).map .read
    | 36 => (s.regs.get? .x15).map fun a => .read (a+8)
    | 40 => (s.regs.get? .x15).map fun a => .write (a-16)
    | 44 => (s.regs.get? .x15).map fun a => .write (a-8)
    | 54 => (s.regs.get? .x10).map fun a => .write (a+72)
    | _ => none)

inductive Traced (c : RunContext) : List Event → RAMMachine → RAMMachine → Prop where
  | nil (s : RAMMachine) : Traced c [] s s
  | next {s t u : RAMMachine} {off : Nat} {ev : Event} {es : List Event}
      (site : off ∈ sites) (pc : s.regs.get? .PC = some (c.addr off))
      (observed : observe c s off = ev)
      (retired : retire.run s = .ok true t) (tail : Traced c es t u) :
        Traced c (ev::es) s u

def iterationTrace (c : RunContext) (i : Nat) : List Event :=
  let src := iterationSource c i
  let dst := slotAddr c.space i
  [event c 18, event c 22, event c 26, event c 30,
    event c 32 (.some (.read src)), event c 36 (.some (.read (src+8))),
    event c 40 (.some (.write dst)), event c 44 (.some (.write (dst+8))),
    event c 48, event c 50]

def exitTrace (c : RunContext) : List Event :=
  [event c 18, event c 22, event c 52, event c 54 (.some (.write (c.space+72))),
    event c 56, event c 58]

def entryPrefix (c : RunContext) : List Event :=
  [event c 0 (.some (.read (c.space+72))), event c 2 (.some (.read c.indexPtr)),
    event c 4, event c 6]

def rejectTrace (c : RunContext) : List Event := [event c 60, event c 62]

def entryTrace (c : RunContext) : List Event :=
  entryPrefix c ++
    (if 12 < (count c).toNat then rejectTrace c
     else if (count c).toNat ≤ (index c).toNat then event c 10 :: rejectTrace c
     else [event c 10, event c 14])

def loopTrace (c : RunContext) (i fuel : Nat) : List Event :=
  Nat.rec (motive := fun _ => Nat → List Event)
    (fun _ => []) (fun _ rest cursor => iterationTrace c cursor ++ rest (cursor+1)) fuel i

def callTrace (c : RunContext) : List Event :=
  let n := (count c).toNat
  let i := (index c).toNat
  if n ≤ 12 ∧ i < n then entryTrace c ++ loopTrace c i (n - 1 - i) ++ exitTrace c
  else entryTrace c

def IterationTraceExpected : Prop :=
  ∀ c s p i n, Platform c → LoopHead c p s i n → n ≤ 12 → i+1 < n →
    ∃ t q, Traced c (iterationTrace c i) s t ∧ LoopHead c q t (i+1) n ∧
      q.link = p.link ∧ t.mem = (copyState c s i).mem

def ExitTraceExpected : Prop :=
  ∀ c p s n, Platform c → LoopHead c p s (n-1) n → 0 < n → n ≤ 12 →
    ∃ t, Traced c (exitTrace c) s t ∧ Returned c t p.link 0 ∧
      t.mem = (Quic.RISCV64.WordRAM.patchWord s (c.physical (c.space+72)) (BitVec.ofNat 64 n - 1)).mem

def EntryTraceExpected : Prop :=
  ∀ c p, CallEntry c p →
    let n := (count c).toNat
    let i := (index c).toNat
    if 12 < n then
      ∃ t, Traced c (entryTrace c) c.initial t ∧ Returned c t p.link 2 ∧ t.mem = c.initial.mem
    else if n ≤ i then
      ∃ t, Traced c (entryTrace c) c.initial t ∧ Returned c t p.link 2 ∧ t.mem = c.initial.mem
    else
      ∃ t q, Traced c (entryTrace c) c.initial t ∧ LoopHead c q t i n ∧
        q.link = p.link ∧ t.mem = c.initial.mem

def CallTraceExpected : Prop :=
  ∀ c p, CallEntry c p →
    ∃ t, Traced c (callTrace c) c.initial t ∧
      Returned c t p.link (Quic.RangeRemove.status (count c).toNat (index c).toNat).toBitVec ∧
      t.mem = (callRAM c).mem

def ObservedTraceExpected : Prop :=
  ∀ c d p q, CallEntry c p → CallEntry d q →
    c.base = d.base → c.space = d.space → c.indexPtr = d.indexPtr →
    count c = count d → index c = index d → p.link = q.link →
    ∃ events t u, Traced c events c.initial t ∧ Traced d events d.initial u ∧
      t.regs.get? .PC = u.regs.get? .PC

end Quic.RangeRemove.RISCV64
