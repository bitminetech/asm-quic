import Proofs.QuicPacketBuildPutArea
import Proofs.QuicPacketBuildARM64PutRun

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

open Quic.TPRead.Registered (readsImage)
open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)
open Quic.TPWrite.ARM64 (read_word)
open Arm64
variable {k : VarField}

theorem addrDistinct {v u : Address} {n m : Nat} (a : (Region.mk v n).Valid)
    (b : (Region.mk u m).Valid) (dis : (Region.mk v n).Disjoint ⟨u,m⟩)
    (i j : Nat) (hi : i < n) (hj : j < m) :
    v + BitVec.ofNat 64 i ≠ u + BitVec.ofNat 64 j := by
  intro eq
  have h := inside_offset a (d := i) (w := 1) hi (by decide)
  have f := inside_offset b (d := j) (w := 1) hj (by decide)
  rw [eq] at h
  exact dis (u + BitVec.ofNat 64 j) (submem h (by simp [Region.Contains])) (submem f (by simp [Region.Contains]))

theorem Loaded.bound (e : Loaded l a) : Bound l a.calls a.b :=
  ⟨e.located.entry,e.incoming.1,e.link,e.located⟩

structure AtPut {os : OS} (a : Invocation os) (k : VarField) (s : Arm64.State) : Prop where
  framed : Framed a s
  value : Quic.StreamFree.Registered.wordAt (bytes s.mem) (VarField.input os.profile a.b) = (k.number a.b).toBitVec
  available : Quic.StreamFree.Registered.wordAt (bytes s.mem) (VarField.cap os.profile a.b) = 8

  pc : s.pc = a.b.child .varint
  live : s.status = .Running
  sp : s.sp = childSP os.profile a.b
  arg : s.readReg64 .x0 = VarField.input os.profile a.b
  cap : s.readReg64 .x1 = VarField.cap os.profile a.b
  out : Vput.ARM64.output s = VarField.out os.profile a.b
  link : s.readReg64 .lr = continuation (a.calls (k.site os.profile))

theorem AtPut.data (h : AtPut a k s) (e : Loaded l a) :
    Vput.ARM64.value s = (k.number a.b).toBitVec ∧ Vput.ARM64.available s = 8 := by
  rw [Vput.ARM64.value,Vput.ARM64.available,h.arg,h.cap,read_word _ _ (VarField.inputValid e.geometry),
    read_word _ _ (VarField.capValid e.geometry)]
  exact ⟨h.value,h.available⟩

theorem AtPut.image (h : AtPut a k s) (z : PutImage a) :
    Vput.ARM64.HasImage (a.b.child .varint) s.mem := by
  apply z.image
  · intro x hit
    have eq := h.framed.outside x (z.protectedData x hit)
    exact congrArg UInt8.toBitVec ((bytes_address s.mem x).symm.trans
      (eq.trans (bytes_address a.initial.mem x)))
  · exact MemoryFrame.perm h.framed

theorem AtPut.core (h : AtPut a k s) (e : Loaded l a) (z : PutImage a) :
    Vput.ARM64.Entry (a.calls (k.site os.profile)).actualEntry s := by
  have g := e.geometry
  have stack : os.profile.stack = 0 := by cases os <;> rfl
  have code := z.valid
  have apart : (Region.mk (VarField.out os.profile a.b) 16).Disjoint (putCode a.b) :=
    fun _ hit => z.stack _ (submem (VarField.outStack g) hit)
  have lt : (Vput.ARM64.value s).toNat < 2^62 := by
    rw [(h.data e).1]
    exact k.bound _
  have sp : s.sp.toNat % 16 = 0 := by
    rw [h.sp,childSP,g.nested_aligned,stack]
  rw [e.bound.child k]

  have aligned : (s.readReg64 .lr).toNat % 4 = 0 := by
    have multiple : putOffset os.profile k % 4 = 0 := by cases k <;> cases os <;> decide +kernel
    have n : os.profile.callLength = 4 := by cases os <;> rfl
    rw [h.link,(e.bound.resume g k).2,n]
    have := z.aligned
    omega
  refine ⟨h.live,h.pc,h.image z,?_,?_,?_,?_,?_,?_,code,?_,?_,?_,lt,?_,?_,?_,aligned,sp⟩ <;>
    simp only [h.arg,h.cap,h.out]
  · exact (VarField.inputAlign g)
  · exact (VarField.capAlign g)
  · exact (VarField.outAlign g)
  · exact (VarField.inputValid g)
  · exact (VarField.capValid g)
  · exact (VarField.outValid g)
  · exact Framed.read e h.framed _ _ (VarField.inputRead g)
  · exact Framed.read e h.framed _ _ (VarField.capacityRead g)
  · exact Framed.write e h.framed _ _ (.inr (.inr ((.inr (VarField.outArea g)))))
  · exact addrDistinct (VarField.inputValid g) (VarField.outValid g) (VarField.inputApart g)
  · exact addrDistinct (VarField.capValid g) (VarField.outValid g) (VarField.capApart g)
  · exact addrDistinct (VarField.outValid g) code apart

theorem AtPut.granted (h : AtPut a k s) (e : Loaded l a) (z : PutImage a) :
    PutLoaded os (a.calls (k.site os.profile)) s := by
  have core := h.core e z
  have img : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (Framed.text e h.framed).linked

  obtain ⟨link,span⟩ := e.bound.linked e.geometry k img
  have valid := subvalid e.geometry.code span
  have apart := VarField.outCode e.geometry span
  rw [← h.out] at apart
  have ret := h.link

  have exec := (MemoryFrame.executable h.framed _ _).trans (e.executable _ _ span)
  cases os <;> exact ⟨core,link,core.stackAligned,exec,ret,valid,apart⟩

end Quic.PacketBuild.ARM64
