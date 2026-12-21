import Proofs.QuicFrameAckARM64SingleTrace
namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Quic.TPRead (copy_size)
open Quic.TPRead.Registered (Before before_append before_cons before_nil before_flatMap before_site count)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

open Quic.TPRead (Stores window)
open Quic.TPRead.Registered (count_eq readsImage)

structure SingleReady (a : Invocation os) (t : Arm64.State)
    (wire : Wire) : Prop where
  frame : Framed a t
  live : t.status = .Running
  pc : t.pc = a.b.child .single
  returning : reg t 30 = resume a.b .first
  sp : t.sp = a.b.fp os.profile
  input : Quic.Vget.ARM64.input t = a.b.slot os.profile
  capacity : Quic.Vget.ARM64.availablePtr t = arg os.profile a.b 8
  output : Quic.Vget.ARM64.output t = arg os.profile a.b 16
  size : Quic.Vget.ARM64.available t = count wire
  data : Stores t.mem.read8 (a.b.slot os.profile) (window wire)

structure SingleGrant (a : Invocation os) : Prop where
  code : (Quic.Baseline.Region.mk (a.b.child .single) Quic.Vget.ARM64.imageBytes.length).Valid
  apart : (a.b.stack os.profile).Disjoint ⟨a.b.child .single,Quic.Vget.ARM64.imageBytes.length⟩
  fixed : ∀ v, (Region.mk (a.b.child .single) Quic.Vget.ARM64.imageBytes.length).Contains v → untouched os.profile a.b v
  initial : Quic.Vget.ARM64.HasImage (a.b.child .single) a.initial.mem

theorem SingleGrant.image (z : SingleGrant a) (s : Arm64.State) (f : Framed a s) :
    Quic.Vget.ARM64.HasImage (a.b.child .single) s.mem := by
  intro i
  obtain ⟨aligned,executable,fetched⟩ := z.initial i
  refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable f _ _).trans executable,?_⟩
  rw [← fetched,Quic.StreamAdvance.ARM64.MemoryFrame.read32 f]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 22 := i.isLt
  exact (z.fixed _ (Quic.HeapAlloc.Registered.offset_in z.code
    (show inside (Region.mk (a.b.child .single) Quic.Vget.ARM64.imageBytes.length) (a.b.child .single) 88 from ⟨Nat.le_refl _,Nat.le_refl _⟩)
    (show 4*i.val+j < 88 by omega))).notWritable

theorem SingleReady.entry (h : SingleReady a s wire) (e : Loaded l a)
    (z : SingleGrant a) :
    Quic.Vget.ARM64.Entry (a.b.child .single) s := by
  have bound : (Quic.Vget.ARM64.available s).toNat ≤ 8 := by
    rw [h.size,count_eq,copy_size];omega
  have ret : (reg s 30).toNat % 4 = 0 := by
    rw [h.returning]
    have here := (Framed.text e h.frame).wrapper ⟨65,by decide⟩
    exact here.1
  apply Decoder.entry e.geometry h.pc h.live h.sp ret h.input h.capacity h.output bound
    (z.image _ h.frame) z.code z.apart
  · intro v n hv _ _
    exact h.frame.read e _ _ (.inr (.inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack os.profile a.b) hv)))))
  · intro v hv
    exact Framed.write e h.frame _ _ (.inr (.inr (.inr hv)))

theorem singleBase (e : Loaded l a) :
    a.b.child .single = (a.calls (leafCall os.profile)).actualEntry := by
  have child := e.located.child (leafCall os.profile)
  rw [show (callSite (leafCall os.profile)).kind = .single by cases os <;> rfl] at child
  exact child

theorem SingleReady.certify (h : SingleReady a s wire)
    (e : Loaded l a) (z : SingleGrant a) :
    RegisteredEntry os (a.calls (leafCall os.profile)) s := by
  have core := h.entry e z
  rw [singleBase e] at core
  have ret : reg s 30 = Vget.Registered.returnPC (a.calls (leafCall os.profile)) :=
    h.returning.trans (resume_eq e .first)
  have text : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (Framed.text e h.frame).linked
  have link : Vget.Registered.LinkedCall os.profile (a.calls (leafCall os.profile))
      s.mem.read8 (Quic.Vget.ARM64.output s) := by
    rw [h.output]
    exact singleBinding e.geometry e.incoming.1 e.link e.located text
  cases os <;> exact ⟨core,link,ret⟩

end Quic.FrameAck.ARM64
