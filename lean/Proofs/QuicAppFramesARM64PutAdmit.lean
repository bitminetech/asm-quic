import Proofs.QuicAppFramesPutArea
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64PutRun

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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
variable {ring : Load os.profile}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)
open Quic.TPWrite.ARM64 (read_word)
open Arm64
variable {k : Field}

theorem Loaded.bound (e : Loaded l a) : Bound l a.calls a.b :=
  ⟨e.located.entry,e.incoming.1,e.link,e.located⟩

structure AtPut {os : OS} (a : Invocation os) (k : Field) (s : Arm64.State) : Prop where
  framed : Framed a s
  value : Quic.StreamFree.Registered.wordAt (bytes s.mem) (Field.input os.profile a.b) = (k.number a.b.q).toBitVec
  available : Quic.StreamFree.Registered.wordAt (bytes s.mem) (Field.cap os.profile a.b) = 8

  pc : s.pc = a.b.child .varint
  live : s.status = .Running
  sp : s.sp = childSP os.profile a.b
  arg : s.readReg64 .x0 = Field.input os.profile a.b
  cap : s.readReg64 .x1 = Field.cap os.profile a.b
  out : Vput.ARM64.output s = Field.out os.profile a.b
  link : s.readReg64 .lr = continuation (a.calls (k.site os.profile))

theorem AtPut.data (h : AtPut a k s) (e : Loaded l a) :
    Vput.ARM64.value s = (k.number a.b.q).toBitVec ∧ Vput.ARM64.available s = 8 := by
  rw [Vput.ARM64.value,Vput.ARM64.available,h.arg,h.cap,read_word _ _ (Field.inputValid e.geometry),
    read_word _ _ (Field.capValid e.geometry)]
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
  have apart : (Region.mk (Field.out os.profile a.b) 16).Disjoint (putCode a.b) :=
    fun _ hit => z.stack _ (submem (Field.outStack g) hit)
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
  · exact (Field.inputAlign g)
  · exact (Field.capAlign g)
  · exact (Field.outAlign g)
  · exact (Field.inputValid g)
  · exact (Field.capValid g)
  · exact (Field.outValid g)
  · exact Framed.read e h.framed _ _ (Field.inputRead g)
  · exact Framed.read e h.framed _ _ (Field.capacityRead g)
  · exact Framed.write e h.framed _ _ (.inr (.inr (.inr (.inr (Field.outArea g)))))
  · exact addrDistinct (Field.inputValid g) (Field.outValid g) (Field.inputApart g)
  · exact addrDistinct (Field.capValid g) (Field.outValid g) (Field.capApart g)
  · exact addrDistinct (Field.outValid g) code apart

theorem AtPut.granted (h : AtPut a k s) (e : Loaded l a) (z : PutImage a) :
    PutLoaded os (a.calls (k.site os.profile)) s := by
  have core := h.core e z
  have img : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (Framed.text e h.framed).linked

  obtain ⟨link,span⟩ := e.bound.linked e.geometry k img
  have valid := subvalid e.geometry.code span
  have apart := Field.outCode e.geometry span
  rw [← h.out] at apart
  have ret := h.link

  have exec := (MemoryFrame.executable h.framed _ _).trans (e.executable _ _ span)
  cases os <;> exact ⟨core,link,core.stackAligned,exec,ret,valid,apart⟩

end Quic.AppFrames.ARM64
