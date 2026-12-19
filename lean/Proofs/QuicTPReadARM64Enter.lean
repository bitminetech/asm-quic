import Proofs.QuicTPReadARM64Arrival

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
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
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def enterLog (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (wire : Wire) :=
  stageLog k p b cur wire ++ passLog k b ++ invokeLog k b

theorem enterLog_public (k : ReadKind) (p : Profile) (b : Buffers) (cur : Address) (x y : Wire)
    (eq : x.length = y.length) : enterLog k p b cur x = enterLog k p b cur y := by
  rw [enterLog,enterLog,stageLog_public k p b cur x y eq]

theorem enter (k : ReadKind) (e : Loaded l a) (c : Children Arm64.State)
    (seg : Segment a.b (bytes s.mem) cur last wire) (ne : wire ≠ [])
    (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (readOffset k))
    (sp : s.sp = a.b.fp os.profile) (src : reg s 0 = cur) (bound : reg s 1 = last) :
    ∃ t, Route engine os.profile a.b c ((enterLog k os.profile a.b cur wire).map Observation.step) s t ∧
      Arrived a k s t cur last wire := by
  obtain ⟨u,first,copy⟩ := stageWindow k e c seg ne f live pc sp src bound
  obtain ⟨v,second,ready⟩ := pass e c copy
  obtain ⟨t,lastStep,arrived⟩ := arrive e c ready
  rw [enterLog,List.map_append,List.map_append]
  exact ⟨t,(first.append second).append lastStep,arrived⟩

variable {k : ReadKind} {origin : Arm64.State}

structure DecoderGrant (a : Invocation os) : Prop where
  code : (Region.mk (a.b.child .varint) Quic.Vget.ARM64.imageBytes.length).Valid
  apart : (a.b.stack os.profile).Disjoint ⟨a.b.child .varint,Quic.Vget.ARM64.imageBytes.length⟩
  image : ∀ s, Framed a s → Quic.Vget.ARM64.HasImage (a.b.child .varint) s.mem

theorem Arrived.entry (h : Arrived a k origin s cur last wire) (e : Loaded l a)
    (z : DecoderGrant a) :
    Quic.Vget.ARM64.Entry (a.b.child .varint) s := by
  have bound : (Quic.Vget.ARM64.available s).toNat ≤ 8 := by
    rw [h.size,count_eq,copy_size];omega
  have ret : (reg s 30).toNat % 4 = 0 := by
    rw [h.returning]
    have here := (Framed.text e h.frame).wrapper ⟨readIndex k+19,by cases k <;> decide⟩
    have eq : callOffset k + 4 = 4 * (readIndex k+19) := by cases k <;> rfl
    rw [resume,eq]
    exact here.1
  apply Decoder.entry e.geometry h.pc h.live h.sp ret h.input h.capacity h.output bound
    (z.image _ h.frame) z.code z.apart
  · intro v n hv _ _
    exact h.frame.read e _ _ (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack os.profile a.b) hv)))
  · intro v hv
    exact Framed.write e h.frame _ _ (.inr hv)

end Quic.TPRead.ARM64
