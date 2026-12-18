import Proofs.QuicCertExtsRISCV64Relative

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



variable {d : Target} {i start : Nat} {critical : Bool}

def memoLog (b : Buffers)  : List Event :=
  [⟨b.entry + 484,4,[(.write,b.slot .linuxRV 48,8)]⟩,
   ⟨b.entry + 486,2,[(.write,b.slot .linuxRV 56,8)]⟩,
   ⟨b.entry + 488,4,[]⟩]

theorem memoScope (e : Loaded load a) :
    Scoped .linuxRV a.b (memoLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 484) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 48,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 486) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 56,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 488) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem memo (e : Loaded load a) {r : Result} (c : Relative a s d i r) :
    ∃ t, Runs a (memoLog a.b) s t ∧ bytes a t = putResult .linuxRV a.b (bytes a s) r ∧
      Rejoin a t d i := by
  have b := c.ready
  have h := b.active
  have g := e.geometry
  have cell0 := (g.slotInside (off := 48) (n := 8) (by decide) (by decide)).1
  have cell1 := (g.slotInside (off := 56) (n := 8) (by decide) (by decide)).1
  have change : LocalChange .linuxRV a.b (bytes a s) (putResult .linuxRV a.b (bytes a s) r) :=
    ChangedWithin.chain (localStore g _ (k := 48) (by decide) _)
      (localStore g _ (k := 56) (by decide) _)
  have p170 : At (a := a) load s 484 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have sp0 : HasWord s 2 (frameBase a.b) := h.stack
  have ptr0 : frameBase a.b + 160 = a.b.slot .linuxRV 48 := slotAt a.b 48
  have align0 : (a.b.slot .linuxRV 48).toNat % 8 = 0 := by
    rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have wr0 : canWrite a.b (a.b.slot .linuxRV 48) 8 :=
    ⟨.inr (.inr (.inr rfl)),align0,.inr cell0⟩
  have w0 : HasWord s 14 (lo r) := c.first
  obtain ⟨r170,p171⟩ := one_store8 e p170 (by decide) (base := 2) (src := 14)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ sp0 w0 160 rfl ptr0 wr0 align0
  let u171 := storeStep load.actualEntry 484 s (a.physical (a.b.slot .linuxRV 48)) 8 (lo r)
  change At (a := a) load u171 486 at p171
  obtain ⟨f0,m0⟩ := store_at e h.frame p171.frame wr0 (off := 484) (w := lo r) rfl
  have sp1 : HasWord u171 2 (frameBase a.b) := h.stack.storeKeep
  have ptr1 : frameBase a.b + 168 = a.b.slot .linuxRV 56 := slotAt a.b 56
  have align1 : (a.b.slot .linuxRV 56).toNat % 8 = 0 := by
    rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have wr1 : canWrite a.b (a.b.slot .linuxRV 56) 8 :=
    ⟨.inr (.inr (.inr rfl)),align1,.inr cell1⟩
  have w1 : HasWord u171 15 (hi r) := c.last.storeKeep
  obtain ⟨r171,p172⟩ := one_store8 e p171 (by decide) (base := 2) (src := 15)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ sp1 w1 168 rfl ptr1 wr1 align1
  let u172 := storeStep load.actualEntry 486 u171 (a.physical (a.b.slot .linuxRV 56)) 8 (hi r)
  change At (a := a) load u172 488 at p172
  obtain ⟨f1,m1⟩ := store_at e f0 p172.frame wr1 (off := 486) (w := hi r) rfl
  obtain ⟨q,f⟩ := one_jal e p172 (by decide) (dest := 548) 60 rfl (pc_relative _ _ rfl) (by decide)
  let t := jumpStep load.actualEntry 488 u172 (address load.actualEntry 548)
  have path := r170.append (r171.append q)
  simp only [observe,e.width,reg2 sp0,reg2 sp1,ptr0,ptr1,List.cons_append,List.nil_append] at path
  have eq : bytes a t = putResult .linuxRV a.b (bytes a s) r := by
    change bytes a u172 = _
    rw [m1,m0];rfl
  rw [←eq] at change
  have bank := bank_update e h.bank change
  have store : Kept s u172 := by
    constructor <;> intro v hv <;> exact hv.storeKeep.storeKeep
  have jump : Kept u172 t := .jump
  have kept := store.chain jump
  have live := kept.live (pc := 548) h (by rw [e.link.current];exact f.pc) (f1.mem f.frame rfl) bank
  refine ⟨t,?_,eq,kept.ready b live,kept.limit _ c.limit⟩
  unfold memoLog;rw [e.link.current];exact path

end Quic.CertExts.RISCV64
