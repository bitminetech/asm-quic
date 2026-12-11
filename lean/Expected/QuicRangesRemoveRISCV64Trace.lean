import Expected.QuicRangesRemoveRISCV64Call

noncomputable section
namespace Quic.RangesRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

inductive Access where
  | read (addr : Address) (width : Nat)
  | write (addr : Address) (width : Nat)
  deriving DecidableEq

structure Event where
  pc : Address
  data : Option Access
  deriving DecidableEq

def event (c : RunContext) (off : Nat) (data : Option Access := none) : Event :=
  ⟨c.addr off, data⟩

def observe (c : RunContext) (s : RAMMachine) (off : Nat) : Event :=
  event c off (match off with
    | 0 => (s.regs.get? .x10).map (fun a => .read a 1)
    | 4 => (s.regs.get? .x11).map (fun a => .read a 8)
    | 6 => (s.regs.get? .x11).map (fun a => .read (a+8) 8)
    | 34 => (s.regs.get? .x17).map (fun a => .read a 8)
    | 38 => (s.regs.get? .x17).map (fun a => .write (a-16) 8)
    | 42 => (s.regs.get? .x17).map (fun a => .read (a+8) 8)
    | 46 => (s.regs.get? .x17).map (fun a => .write (a-8) 8)
    | 56 => (s.regs.get? .x10).map (fun a => .write a 1)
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
  [event c 20, event c 24, event c 28, event c 32,
    event c 34 (.some (.read src 8)), event c 38 (.some (.write dst 8)),
    event c 42 (.some (.read (src+8) 8)), event c 46 (.some (.write (dst+8) 8)),
    event c 50, event c 52]

def exitTrace (c : RunContext) : List Event :=
  [event c 20, event c 24, event c 54, event c 56 (.some (.write c.space 1)),
    event c 60, event c 62]

def entryPrefix (c : RunContext) : List Event :=
  [event c 0 (.some (.read c.space 1)), event c 4 (.some (.read c.indexPtr 8)),
    event c 6 (.some (.read (c.indexPtr+8) 8)), event c 8]

def rejectTrace (c : RunContext) : List Event := [event c 64, event c 66]

def entryTrace (c : RunContext) : List Event :=
  entryPrefix c ++
    (if (capacity c).toNat < (count c).toNat then rejectTrace c
     else if (count c).toNat ≤ (index c).toNat then event c 12 :: rejectTrace c
     else [event c 12, event c 16])

def loopTrace (c : RunContext) (i fuel : Nat) : List Event :=
  Nat.rec (motive := fun _ => Nat → List Event)
    (fun _ => []) (fun _ rest cursor => iterationTrace c cursor ++ rest (cursor+1)) fuel i

def callTrace (c : RunContext) : List Event :=
  let n := (count c).toNat
  let i := (index c).toNat
  if n ≤ (capacity c).toNat ∧ i < n then entryTrace c ++ loopTrace c i (n - 1 - i) ++ exitTrace c
  else entryTrace c

def IterationTraceExpected : Prop :=
  ∀ c s p i n, Platform c → LoopHead c p s i n → n ≤ (capacity c).toNat → i+1 < n →
    ∃ t q, Traced c (iterationTrace c i) s t ∧ LoopHead c q t (i+1) n ∧
      q.link = p.link ∧ t.mem = (copyState c s i).mem

def ExitTraceExpected : Prop :=
  ∀ c p s n, Platform c → LoopHead c p s (n-1) n → 0 < n → n ≤ (capacity c).toNat →
    ∃ t, Traced c (exitTrace c) s t ∧ Returned c t p.link 0 ∧
      t.mem = (patchRAM s (c.physical c.space) ((BitVec.ofNat 64 n - 1).truncate 8)).mem

def EntryTraceExpected : Prop :=
  ∀ c p, CallEntry c p →
    let n := (count c).toNat
    let i := (index c).toNat
    if (capacity c).toNat < n then
      ∃ t, Traced c (entryTrace c) c.initial t ∧ Returned c t p.link 2 ∧ t.mem = c.initial.mem
    else if n ≤ i then
      ∃ t, Traced c (entryTrace c) c.initial t ∧ Returned c t p.link 2 ∧ t.mem = c.initial.mem
    else
      ∃ t q, Traced c (entryTrace c) c.initial t ∧ LoopHead c q t i n ∧
        q.link = p.link ∧ t.mem = c.initial.mem

def CallTraceExpected : Prop :=
  ∀ c p, CallEntry c p →
    ∃ t, Traced c (callTrace c) c.initial t ∧
      Returned c t p.link (Quic.RangesRemove.status (count c).toNat (index c).toNat (capacity c).toNat).toBitVec ∧
      t.mem = (callRAM c).mem

def ObservedTraceExpected : Prop :=
  ∀ c d p q, CallEntry c p → CallEntry d q →
    c.base = d.base → c.space = d.space → c.indexPtr = d.indexPtr →
    count c = count d → index c = index d → capacity c = capacity d → p.link = q.link →
    ∃ events t u, Traced c events c.initial t ∧ Traced d events d.initial u ∧
      t.regs.get? .PC = u.regs.get? .PC

end Quic.RangesRemove.RISCV64
