import Expected.QuicAckFrameARM64Children
import Proofs.QuicAckFrameARM64Bytes
import Proofs.QuicAckFrameStage
import Proofs.QuicAckFrameRoute
import Proofs.QuicVputARM64Baseline

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}

theorem Loaded.bound (e : Loaded l a) : Bound l a.calls a.b :=
  ⟨e.located.entry,e.incoming.1,e.link,e.located⟩

structure Prepared {os : OS} (a : Invocation os) (k : Fin 6) (v : Varint) (s : State) : Prop where
  framed : Framed a s
  staged : Staged os.profile a.b (bytes s.mem) v

  pc : s.pc = a.b.child .put
  live : s.status = .Running
  sp : s.sp = a.b.childSP os.profile
  arg : s.readReg64 .x0 = a.b.work os.profile
  cap : s.readReg64 .x1 = a.b.cap os.profile
  out : Vput.ARM64.output s = a.b.out os.profile
  link : s.readReg64 .lr = continuation (a.calls k)

theorem Prepared.data (h : Prepared a k v s) (e : Loaded l a) :
    Vput.ARM64.value s = number v ∧ Vput.ARM64.available s = 8 := by
  rw [Vput.ARM64.value,Vput.ARM64.available,h.arg,h.cap,read_word _ _ e.geometry.valueCell.fit,
    read_word _ _ e.geometry.capCell.fit]
  exact ⟨h.staged.value,h.staged.available⟩

theorem Prepared.image (h : Prepared a k v s) (z : Environment a) :
    Vput.ARM64.HasImage (a.b.child .put) s.mem := by
  apply z.image
  · intro x hit
    exact MemoryFrame.outside h.framed x (fun yes => yes.elim
      (fun q => z.answer x q hit) (fun rest => rest.elim
        (fun q => z.state x q hit) (fun q => z.stack x (submem (Geometry.scratchStack _ _) q) hit)))
  · exact MemoryFrame.perm h.framed

theorem Prepared.core (h : Prepared a k v s) (e : Loaded l a) (z : Environment a) :
    Vput.ARM64.Entry (a.calls k).actualEntry s := by
  have g := e.geometry
  have stack : os.profile.stack = 0 := by cases os <;> rfl
  have valid := g.valueCell
  have cap := g.capCell
  have out := g.outCell
  have code := z.valid
  have apart : (Region.mk (a.b.out os.profile) 16).Disjoint (putCode a.b) :=
    fun _ hit => z.stack _ (submem (Geometry.inStack g.outArea) hit)
  have lt : (Vput.ARM64.value s).toNat < 2^62 := by
    rw [(h.data e).1,numberNat]
    exact v.isLt
  have sp : s.sp.toNat % 16 = 0 := by
    rw [h.sp,g.child_aligned,stack]
  rw [e.bound.child k]

  have aligned : (s.readReg64 .lr).toNat % 4 = 0 := by
    have all : ∀ i : Fin 6, putOffset os.profile i % 4 = 0 := by cases os <;> decide +kernel
    have n : os.profile.callLength = 4 := by cases os <;> rfl
    rw [h.link,(e.bound.resume g k).2,n]
    have := all k
    have := z.aligned
    omega
  refine ⟨h.live,h.pc,h.image z,?_,?_,?_,?_,?_,?_,code,?_,?_,?_,lt,?_,?_,?_,aligned,sp⟩ <;>
    simp only [h.arg,h.cap,h.out]
  · exact valid.aligned
  · exact cap.aligned
  · exact out.aligned
  · exact valid.fit
  · exact cap.fit
  · exact g.outValid
  · exact Framed.read e h.framed _ _ (.inr (.inr (.inr valid.read)))
  · exact Framed.read e h.framed _ _ (.inr (.inr (.inr cap.read)))
  · exact Framed.write e h.framed _ _ (.inr (.inr g.outArea))
  · exact addrDistinct valid.fit g.outValid g.valueApart
  · exact addrDistinct cap.fit g.outValid g.capApart
  · exact addrDistinct g.outValid code apart

theorem Prepared.granted (h : Prepared a k v s) (e : Loaded l a) (z : Environment a) :
    PutLoaded os (a.calls k) s := by
  have core := h.core e z
  have img : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (Framed.text e h.framed).linked

  obtain ⟨link,span⟩ := e.bound.linked e.geometry k img
  have valid := subvalid e.geometry.code span
  have apart := e.geometry.outCode span
  rw [← h.out] at apart
  have ret := h.link

  have exec := (MemoryFrame.executable h.framed _ _).trans (e.executable _ _ span)
  cases os <;> exact ⟨core,link,core.stackAligned,exec,ret,valid,apart⟩

end Quic.AckFrame.ARM64
