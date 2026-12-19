import Proofs.QuicCryptoOutRISCV64Bank
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def packLog (p : Buffers) : List Event :=
  [⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 78, 2, []⟩,
   ⟨p.entry + 80, 4, [(.write, p.allocRequest .linuxRV,8)]⟩]

theorem packScope (e : Loaded load a) :
    Scoped .linuxRV a.b (packLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  refine Scoped.cons (g.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 78) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, a.b.allocRequest .linuxRV,8) from .inr g.request.1))) ?_
  exact Scoped.empty

structure Packed (a : Invocation) (s : RAMMachine) : Prop where
  base : Base a s 82
  held : Held a s
  stage : Staged .linuxRV a.b (bytes a s) a.x.arena

theorem pack (e : Loaded load a) (c : Active a s 76) :
    ∃ t, Runs a (packLog a.b) s t ∧ Packed a t := by
  have bank : Bank a (bytes a s) := ⟨c.bank⟩
  have p := c.here
  have p28 := c.here
  rw [e.caller] at p28
  obtain ⟨r28,p29⟩ := lui28 e p28
  let u29 := regStep load.actualEntry 76 s 5 (4096)
  change At (a := a) load u29 78 at p29
  have lhs29 : HasWord u29 5 (4096) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r29,p30⟩ := one_addi e p29 (by decide) (src := 5) (dst := 5) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs29 4080 rfl
  let u30 := regStep load.actualEntry 78 u29 5 (4080)
  change At (a := a) load u30 80 at p30
  have sp : HasWord u30 2 (frameBase a.b) := ((c.sp).regKeep (by decide)).regKeep (by decide)
  have value : HasWord u30 5 4080 := word_set (n := 5) (validReg _ (by decide)) _
  have ok : canWrite a.b (a.b.allocRequest .linuxRV) 8 :=
    ⟨.inr (.inr rfl),e.geometry.request.2.2,.inr e.geometry.request.1⟩
  obtain ⟨r30,p31⟩ := one_store8 e p30 (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.allocRequest .linuxRV) sp value 112 rfl rfl ok ok.2.1
  let u31 := storeStep load.actualEntry 80 u30 (a.physical (a.b.allocRequest .linuxRV)) 8 ((4080 : Address).setWidth (8*8))
  change At (a := a) load u31 82 at p31
  obtain ⟨frame,mem⟩ := store_at e (c.framed.mem p30.frame rfl) p31.frame ok (off := 80) (w := 4080) rfl
  have run := r28.append (r29.append r30)
  simp only [observe,e.width,reg2 sp,List.cons_append,List.nil_append] at run
  have carried : Held a u31 := by
    refine ⟨?_,(((c.state).regKeep (by decide)).regKeep (by decide)).storeKeep,(((c.msg).regKeep (by decide)).regKeep (by decide)).storeKeep,(((c.slot).regKeep (by decide)).regKeep (by decide)).storeKeep,(((c.tls).regKeep (by decide)).regKeep (by decide)).storeKeep,(((c.count).regKeep (by decide)).regKeep (by decide)).storeKeep⟩
    rw [mem];exact bank.store e (requestLocal e).1 _
  refine ⟨u31,?_,carried.base ?_ sp.storeKeep frame,carried,?_⟩
  · unfold packLog;rw [e.entry];exact run
  · rw [e.caller];exact p31
  · rw [mem];exact staging e c.view

end Quic.CryptoOut.RISCV64
