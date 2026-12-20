import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Feed

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q} {j : Field}

def oneFieldLog (p : Profile) (b : Buffers) (fit : representable b.q) (j : Field) :=
  feedLog p b j ++ copyLog p b fit j 0 (j.encoded b.q fit).length

theorem writeField (e : Loaded l a) (w : Writing a fit s (feedPC j) (beforeField a.b.q fit j)) :
    ∃ t, Path engine os.profile a.b (oneFieldLog os.profile a.b fit j) s t ∧
      Writing a fit t (nextPC j) (beforeField a.b.q fit j ++ j.encoded a.b.q fit) := by
  obtain ⟨u,setup,ready⟩ := beginField e w
  obtain ⟨t,path,final⟩ := copyField e ready
  exact ⟨t,setup.append path,final⟩

theorem oneFieldScope (e : Loaded l a) (reach : reachesReader a.b.q fit) (j : Field) :
    Scoped os.profile a.b (oneFieldLog os.profile a.b fit j) :=
  (feedScope e j).append (copyScope e reach (Nat.zero_add _))

theorem oneFieldCost (p : Profile) (b : Buffers) (fit : representable b.q) (j : Field) :
    (oneFieldLog p b fit j).length ≤ 50 := by
  have feed : (feedLog p b j).length = 2 := rfl
  have := j.small b.q fit
  rw [oneFieldLog,List.length_append,feed,copyCost]
  omega

def fieldsLog (p : Profile) (b : Buffers) (fit : representable b.q) :=
  tagLog p b ++ oneFieldLog p b fit .streamID ++ oneFieldLog p b fit .streamOffset

theorem fieldsCost (p : Profile) (b : Buffers) (fit : representable b.q) :
    (fieldsLog p b fit).length ≤ 106 := by
  have tag : (tagLog p b).length = 6 := rfl
  have := oneFieldCost p b fit .streamID
  have := oneFieldCost p b fit .streamOffset
  rw [fieldsLog,List.length_append,List.length_append,tag]
  omega

theorem fieldsScope (e : Loaded l a) (reach : reachesReader a.b.q fit) :
    Scoped os.profile a.b (fieldsLog os.profile a.b fit) :=
  ((tagScope e reach).append (oneFieldScope e reach .streamID)).append
    (oneFieldScope e reach .streamOffset)

theorem writeFields (e : Loaded l a) (res : CheckedReader a fit s 0) (reach : reachesReader a.b.q fit) :
    ∃ t, Path engine os.profile a.b (fieldsLog os.profile a.b fit) s t ∧
      Writing a fit t 384 (beforePair a.b.q fit) := by
  obtain ⟨u,first,tagged⟩ := writeTag e res reach
  obtain ⟨v,id,mid⟩ := writeField (j := .streamID) e tagged
  obtain ⟨t,off,done⟩ := writeField (j := .streamOffset) e mid
  exact ⟨t,(first.append id).append off,done⟩

end Quic.StreamFrame.ARM64
