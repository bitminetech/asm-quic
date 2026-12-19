import Proofs.QuicTPWriteRISCV64Grant
import Proofs.QuicTPIntRISCV64Baseline
import Proofs.QuicTPWriteRoute

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
open Quic.TPInt.RISCV64.RegisteredTarget (Call model)

structure Certificate (a : Invocation) (k : Fin 6) (s : RAMMachine) (key v : Varint)
    (c : Call) : Prop where
  initial : c.s = s
  base : c.load.base = a.b.child .integer
  slide : c.load.slide = a.caller.slide
  site : c.load.edge.site = (a.calls k).linkedCall
  target : c.load.ret = continuation (a.calls k)
  lease : c.lease = loan .linuxRV a.b (exec a)
  phys : c.phys = a.physical
  input : c.plan.input = setupData a.b key v
  stack : c.plan.originalSP = a.b.childSP .linuxRV
  id : c.plan.idPointer = field .linuxRV a.b 0
  cap : c.plan.capacityPointer = field .linuxRV a.b 16
  schedule : Schedule a s c.plan
  finish : c.plan.finish = finalData a k s (assembled c.plan.stage)
  done : Assembled a s (stageDone (a.b.child .integer) 2 (c.plan.stage 2)) (assembled c.plan.stage)

theorem Prepared.schedule (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a)
    {st mode} {f : Fin 3 → StagePlan}
    (w : WidthGrant (savedState a s 13) (a.b.child .integer) (setupData a.b key v)
      (widthContext a (widthStart a s key v) st mode))
    (r : Chain a key v (planFor a k s key v (widthContext a (widthStart a s key v) st mode) f)) :
    Schedule a s (planFor a k s key v (widthContext a (widthStart a s key v) st mode) f) := by
  have place := admitWidth _ _ _ _ w (h.setup e z) (smallWord_valid v)
  refine ⟨h.savedLink.symm,?_,?_,fun i => (r i).inputs.2⟩
  · unfold reg
    rw [h.value,Option.getD_some,h.valueWord]
    exact place.value
  · intro i
    unfold reg
    rw [h.arg,h.value,Option.getD_some,Option.getD_some,h.idWord,h.valueWord,(r i).inputs.1]
    have wid : widthArgument (smallWord v) = lengthWord v := by
      rw [widthArgument,dif_pos (smallWord_valid v)]
      rfl
    change stageValue key v i = writerArgument (smallWord key) (smallWord v) i
    rw [stageValue,writerArgument,wid]

theorem Loaded.byteUnique (e : Loaded l a) {x y : Address}
    (hx : (a.b.scratch .linuxRV).Contains x) (alias : a.physical x = a.physical y) : x = y := by
  have w : canWrite a.b x 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inr ⟨hx.1,hx.2⟩)⟩
  simpa using e.writeInjective x y 1 w 0 (by decide) (by simpa using alias)

theorem Prepared.call (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    ∃ c, Certificate a k s key v c := by
  obtain ⟨load,d⟩ := h.ticketFor e z
  obtain ⟨st,mode,w⟩ := h.widthPlace e z
  have step := h.widthResult e z w
  obtain ⟨f,r⟩ := step.chain e z k
  let p := planFor a k s key v (widthContext a (widthStart a s key v) st mode) f
  refine ⟨⟨s,load,loan .linuxRV a.b (exec a),p,a.physical,?_,d.target.symm,?_,d.rights,d.text,
    fun _ => h.framed.backed z,fun _ _ hx _ => e.byteUnique hx,fun _ _ => rfl,
    e.slot_step (m := 136) (by decide) (by decide),?_,?_,?_,fun _ _ => rfl,fun i => (r i).padding⟩,
    rfl,d.base,d.slide,d.site,d.target,rfl,rfl,rfl,rfl,rfl,rfl,h.schedule e z w r,rfl,r.done e z step⟩
  · rw [d.base]; exact h.grant e z w r
  · rw [d.base]; exact e.away k
  · intro i j hj
    change (f i).leaf.physical + BitVec.ofNat 64 j = slot a (160+j)
    have addr : (f i).leaf.physical = a.physical (temp a.b 160) := (r i).physical
    rw [addr,slot,temp_step,z.contiguous _ hj]
  · intro i hi j hj
    exact e.slot_step (m := 8 * i) (by omega) (by omega) j hj
  · intro j hj
    exact (e.writeLinear _ _ (e.localField (j := 32) (by decide) (by decide)).write _ hj).symm

end Quic.TPWrite.RISCV64
