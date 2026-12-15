import Proofs.QuicStreamLostBounds
import Proofs.QuicStreamLostRISCV64Setup
noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

def child (c : Call) (s : RAMMachine) : RangesAdd.RISCV64.Invocation :=
  ⟨s,fun a => some (c.g.physical a),mapping c.g,protectedBytes c.g,c.g.d.b.state+128,
    c.g.d.b.arg .linuxRV,c.g.physical (c.g.d.b.state+128)⟩

theorem Launched.layout (h : Launched c s) :
    RangesAdd.RISCV64.layout c.g.d.childLoad (child c s) = c.g.d.b.child .linuxRV := by
  simp only [RangesAdd.RISCV64.layout,child,RangesAdd.RISCV64.continuation,h.ready.sp,
    c.g.d.loaded.target,c.g.d.childPC]
  rfl

theorem Launched.still (h : Launched c s) (ok : RangesAdd.RISCV64.stable (child c s) t) :
    stable c.g t := h.ready.stable.extend (restrictFrame ok)

theorem Launched.read (h : Launched c s) (ok : RangesAdd.RISCV64.stable (child c s) t)
    {v : Address} {n : Nat} (rd : canRead c.g.d.b v n) :
    RangesAdd.RISCV64.readGrant (child c s) t v n := by
  have st := h.still ok
  obtain ⟨tr,mem,eff,_⟩ := c.loaded.loads t st v n rd
  obtain ⟨status,mode,get,pv,tl⟩ := c.loaded.translation t st
  exact ⟨⟨c.g.physical v,tr,mem⟩,eff,rd.2.1,status,mode,get,pv,(c.loaded.live t st).1,tl⟩

theorem listWord (c : Call) {i : Nat} (fit : i+8 ≤ 72) (align : i % 8 = 0) :
    canWrite c.g.d.b (c.g.d.b.state+128+BitVec.ofNat 64 i) 8 := by
  obtain ⟨nat,ok⟩ := c.g.d.listRoom fit
  exact ⟨rfl,by rw [nat];have := c.g.d.valid.aligned.1;omega,.inl ok⟩

theorem listByte (c : Call) {i : Nat} (fit : i < 72) :
    let a := c.g.d.b.state+128+BitVec.ofNat 64 i
    (∀ v, c.g.physical a = c.g.physical v → a = v) ∧
      ¬ protectedBytes c.g (c.g.physical a).toNat := by
  let j := i - i % 8
  have grant := listWord c (i := j) (by unfold j;omega) (by unfold j;omega)
  have pos : i % 8 < 8 := by omega
  have sum : j + i % 8 = i := by unfold j;omega
  have eq : c.g.d.b.state+128+BitVec.ofNat 64 i =
      c.g.d.b.state+128+BitVec.ofNat 64 j+BitVec.ofNat 64 (i%8) := by
    rw [BitVec.add_assoc (c.g.d.b.state+128),← BitVec.ofNat_add,sum]
  dsimp only
  rw [eq]
  exact ⟨fun v => c.loaded.writeInjective _ v _ grant _ pos,protectedStore c _ _ grant _ pos⟩

theorem Launched.admitted (h : Launched c s) :
    RangesAdd.RISCV64.Admitted c.g.d.childLoad (child c s) := by
  have size : RangesAdd.Registered.listBytes (RangesAdd.RISCV64.bytes (child c s) (child c s).state)
      (RangesAdd.RISCV64.layout c.g.d.childLoad (child c s)) = 72 := by
    rw [h.layout];exact c.g.d.childBytes h.args
  have ret : RangesAdd.RISCV64.continuation c.g.d.childLoad = c.g.d.b.resume .linuxRV := by
    rw [RangesAdd.RISCV64.continuation,c.g.d.childPC];rfl
  refine ⟨?_,?_,⟨h.list,h.input⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.layout];exact c.g.d.childLinked h.args h.ready.view.code
  · rw [c.g.d.loaded.target];exact h.pc
  · rw [ret];exact h.link
  · rw [c.g.d.childLoad.entryIdentity,c.g.d.loaded.callee,
      c.g.d.childLoad.elfFixed (Or.inr (Or.inr rfl))]
    decide +kernel
  · rw [ret,(destination c).2];exact alignedCode c (by decide)
  · intro t ok a
    change mappedRead c.g.physical t a = (mappedBytesView c.g.physical t a.toNat).toBitVec
    simp [mappedBytesView,a.isLt]
  · rw [size];exact c.loaded.listValid
  · rw [size];exact fun i hi => congrArg some (c.loaded.listLinear i hi)
  · rw [size]
    intro a i hi eq
    change some (c.g.physical a) = some (c.g.physical (c.g.d.b.state+128)+BitVec.ofNat 64 i) at eq
    rw [← c.loaded.listLinear i hi] at eq
    exact ((listByte c hi).1 a (Option.some.inj eq.symm)).symm
  · rw [size]
    intro i hi
    change ¬ protectedBytes c.g (c.g.physical (c.g.d.b.state+128)+BitVec.ofNat 64 i).toNat
    rw [← c.loaded.listLinear i hi];exact (listByte c hi).2
  · intro t off ok ho pc
    rw [c.g.d.loaded.target]
    have st := h.still ok
    exact ⟨(c.loaded.live _ st).2.1,(c.loaded.live _ st).2.2,c.loaded.childFetch t st off ho⟩
  · rw [size]
    intro t i w ok width bound align
    obtain ⟨eq,room⟩ := c.g.d.listRoom bound
    apply h.read ok
    refine ⟨width,?_,.inl room⟩
    change (c.g.d.b.state+128+BitVec.ofNat 64 i).toNat % w = 0
    rw [eq]
    have := c.g.d.valid.aligned.1
    rcases width with rfl | rfl <;> omega
  · intro t i ok index
    obtain ⟨eq,room⟩ := c.g.d.inputRoom (i := i) (w := 8) (by omega)
    apply h.read ok
    refine ⟨.inr rfl,?_,.inr (.inr room)⟩
    change (c.g.d.b.arg .linuxRV + BitVec.ofNat 64 i).toNat % 8 = 0
    rw [eq];have := c.g.d.argBounds.2.2.1;omega
  · exact fun t ok => c.loaded.listCount t (h.still ok)
  · rw [size];exact fun t i ok => c.loaded.listWords t (h.still ok) i

end Quic.StreamLoss.RVBody
