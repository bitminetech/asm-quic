import Proofs.QuicCryptoOutRISCV64Front
import Proofs.QuicCryptoOutDescriptor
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

def formLog (p : Buffers) : List Event :=
  [⟨p.entry + 128, 4, [(.write, frameBase p+112,8)]⟩,
   ⟨p.entry + 130, 2, [(.write, frameBase p+120,8)]⟩]

theorem formScope (e : Loaded load a) :
    Scoped .linuxRV a.b (formLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  refine Scoped.cons (g.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b+112,8) from .inr (frameStore e 112 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 130) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, frameBase a.b+120,8) from .inr (frameStore e 120 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem descriptorAddr (b : Buffers) :
    b.descriptor .linuxRV = frameBase b + 112 := by
  rfl

theorem offsetAddr (b : Buffers) :
    b.descriptor .linuxRV + 8 = frameBase b + 120 := by
  rw [descriptorAddr,BitVec.add_assoc];rfl

structure Formed (a : Invocation) (s : RAMMachine) : Prop where
  base : Base a s 132
  held : Held a s
  args : Descriptor .linuxRV a.b a.x (bytes a s)

theorem form (e : Loaded load a) (d : Prepared a s) :
    ∃ z, Runs a (formLog a.b) s z ∧ Formed a z := by
  have c := d.held
  have h := d.base
  have p46 := h.here
  obtain ⟨lo,hi,pos⟩ := e.geometry.descriptorCells
  have loc0 : LocalSlot a (a.b.descriptor .linuxRV) := by
    have eq : a.b.descriptor .linuxRV = a.b.allocRequest .linuxRV := by rfl
    rw [eq];exact (requestLocal e).1
  have loc1 : LocalSlot a (a.b.descriptor .linuxRV + 8) := by
    unfold LocalSlot at *
    omega
  rw [e.caller] at p46
  have f46 := h.framed
  have sp46 : HasWord s 2 (frameBase a.b) := h.sp
  have wr46 : canWrite a.b (a.b.descriptor .linuxRV) 8 := ⟨by decide,lo.aligned,.inr lo.write⟩
  obtain ⟨r46,p47⟩ := one_store8 e p46 (by decide) (base := 2) (src := 21)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 a.x.request.count) _ sp46 c.count 112 rfl rfl wr46 lo.aligned
  let u47 := storeStep load.actualEntry 128 s (a.physical (a.b.descriptor .linuxRV)) 8 (((BitVec.ofNat 64 a.x.request.count) : Address).setWidth 64)
  change At (a := a) load u47 130 at p47
  obtain ⟨f47,mem0⟩ := store_at e (s := s) f46 p47.frame wr46 (w := BitVec.ofNat 64 a.x.request.count) (off := 128) rfl
  have sp47 : HasWord u47 2 (frameBase a.b) := h.sp.storeKeep
  have wr47 : canWrite a.b (a.b.descriptor .linuxRV + 8) 8 := ⟨by decide,hi.aligned,.inr hi.write⟩
  obtain ⟨r47,p48⟩ := one_store8 e p47 (by decide) (base := 2) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ (0) _ sp47 rfl 120 rfl (offsetAddr a.b).symm wr47 hi.aligned
  let u48 := storeStep load.actualEntry 130 u47 (a.physical (a.b.descriptor .linuxRV + 8)) 8 (((0) : Address).setWidth 64)
  change At (a := a) load u48 132 at p48
  obtain ⟨f48,mem1⟩ := store_at e (s := u47) f47 p48.frame wr47 (w := 0) (off := 130) rfl
  rw [mem0] at mem1
  have arg : Descriptor .linuxRV a.b a.x (bytes a u48) := by
    rw [mem1];exact describe e.geometry d.good (mirrorStack e.geometry d.data lo.read _) (wordWritten _ _ _)
  have bank : Bank a (bytes a u48) := by
    rw [mem1];exact (c.bank.store e loc0 _).store e loc1 _
  have kept : Held a u48 := ⟨bank,c.state.storeKeep.storeKeep,c.msg.storeKeep.storeKeep,c.slot.storeKeep.storeKeep,c.tls.storeKeep.storeKeep,c.count.storeKeep.storeKeep⟩
  have path := r46.append r47
  simp only [observe,e.width,reg2 sp46,reg2 sp47,List.cons_append,List.nil_append] at path
  refine ⟨u48,?_,kept.base ?_ h.sp.storeKeep.storeKeep f48,kept,arg⟩
  · unfold formLog;rw [e.entry];exact path
  · rw [e.caller];exact p48

end Quic.CryptoOut.RISCV64
