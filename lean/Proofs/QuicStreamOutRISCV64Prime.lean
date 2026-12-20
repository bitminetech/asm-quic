import Proofs.QuicStreamOutCells
import Proofs.QuicStreamOutRISCV64ControlSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def controlSlots (a : Invocation) : List (Nat × Address) :=
  (120,8)::saved a.initial

structure Primed {l : Load .linuxRV} (a : Invocation) (t : RAMMachine) : Prop where
  atSite : At (a := a) l t 88
  bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (controlSlots a)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  arena : HasWord t 25 (a.b.arena)
  packet : HasWord t 21 (a.b.packet)
  stream : HasWord t 18 (a.b.stream)
  connection : HasWord t 9 (a.b.connection)
  cursor : HasWord t 19 (a.b.cursor)
  limit : HasWord t 20 (a.b.cursor + BitVec.ofNat 64 a.b.q.room)
  slot : HasWord t 23 (a.b.q.slot.toBitVec.setWidth 64)
  report : HasWord t 26 (a.b.report)
  space : HasWord t 24 (a.b.request+16)
  start : HasWord t 27 (a.b.cursor)

def primeLog (b : Buffers) : List Event :=
  [⟨address b.entry 82,fetchWidth (address b.entry 82) 82,[(.read,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry 84,fetchWidth (address b.entry 84) 84,[]⟩,
   ⟨address b.entry 86,fetchWidth (address b.entry 86) 86,[(.write,cell .linuxRV b 120,8)]⟩]

theorem primeControls (e : Loaded l a) (h : AfterIndex (l := l) a s) :
    ∃ t, Path engine .linuxRV a.b (primeLog a.b) s t ∧ Primed (l := l) a t ∧
      Scoped .linuxRV a.b (primeLog a.b) := by
  have g := e.geometry
  have hit : (120,a.b.q.slot.toBitVec.setWidth 64) ∈ returnedSlots a := List.mem_cons_self
  have rd := h.bank.cellRead g hit
  have valid := h.bank.cellValid g hit
  have wr := g.cellWrite (i := 120) (by decide)
  have old : Installed .linuxRV a.b (bytes a a.initial) (bytes a s)
      (saved a.initial) :=
    h.bank.drop.drop
  have p0 := h.atSite
  have ok : canRead a.b (cell .linuxRV a.b 120) 8 :=
    ⟨by decide,(h.bank.aligned _ _ hit).2.2,rd⟩
  have value : mappedBytes (mapping a s) (cell .linuxRV a.b 120) 8 = a.b.q.slot.toBitVec.setWidth 64 :=
    (mappedWord valid rfl).trans (h.bank.value _ _ hit)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 23) (by decide +kernel)
    (inst82 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sp 120 rfl (cell .linuxRV a.b 120) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv0 p1
  let u1 := regStep l.actualEntry 82 s 23 (a.b.q.slot.toBitVec.setWidth 64)
  change At (a := a) l u1 84 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 82,
    fetchWidth (address l.actualEntry 82) 82,[(.read,reg s .x2+120,8)]⟩] s u1 at r0
  rw [← e.located.entry,reg2 h.sp] at r0
  have idx : HasWord u1 23 (a.b.q.slot.toBitVec.setWidth 64) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 5) (by decide +kernel)
    (inst84 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  let u2 := regStep l.actualEntry 84 u1 5 8
  change At (a := a) l u2 86 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 84,fetchWidth (address l.actualEntry 84) 84,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have sp : HasWord u2 2 (a.b.fp .linuxRV) := (h.sp.regKeep (by decide)).regKeep (by decide)
  have cap : HasWord u2 5 8 := word_set (validReg _ (by decide)) _
  have slot := wordSlot g (d := 120) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 5) (by decide +kernel)
    (inst86 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 120) sp cap 120 rfl rfl slot.1 slot.1.2.1
  let u3 := storeStep l.actualEntry 86 u2 (a.physical (cell .linuxRV a.b 120)) 8 ((8 : Address).setWidth (8*8))
  change At (a := a) l u3 88 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 86,fetchWidth (address l.actualEntry 86) 86,
    [(.write,reg u2 .x2+120,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,reg2 sp] at r2
  have mem := slot_store (off := 86) (w := 8) (s := u2) e slot
  have bank3 := old.push (i := 120) (w := 8) g (by decide) (by decide) (by simp [saved]) mem
  have keep (i : Nat) (v : Address) (src : HasWord s i v)
      (h1 : xreg i ≠ .x23) (h2 : xreg i ≠ .x5) : HasWord u3 i v :=
    by
    apply HasWord.storeKeep
    apply HasWord.regKeep _ h2
    apply HasWord.regKeep _ h1
    exact src
  refine ⟨u3,r0.append (r1.append r2),⟨p3,bank3,sp.storeKeep,
    keep _ _ h.arena (by decide) (by decide),
    keep _ _ h.packet (by decide) (by decide),
    keep _ _ h.stream (by decide) (by decide),
    keep _ _ h.connection (by decide) (by decide),
    keep _ _ h.cursor (by decide) (by decide),
    keep _ _ h.limit (by decide) (by decide),
    (idx.regKeep (by decide)).storeKeep,
    keep _ _ h.report (by decide) (by decide),
    keep _ _ h.space (by decide) (by decide),
    keep _ _ h.start (by decide) (by decide)⟩,?_⟩
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 82)
    (by change 82 + _ ≤ 1040;have := (fw 82).2;omega) (fw 82).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 120,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 84)
    (by change 84 + _ ≤ 1040;have := (fw 84).2;omega) (fw 84).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 86)
    (by change 86 + _ ≤ 1040;have := (fw 86).2;omega) (fw 86).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 120,8)) wr)) ?_
  exact .empty

end Quic.StreamOut.RISCV64
