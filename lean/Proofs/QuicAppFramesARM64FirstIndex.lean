import Proofs.QuicAppFramesARM64TestIndex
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

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {n : Nat} {index : Address}

def AtIndex (a : Invocation os) (s : Arm64.State) (m : Bytes) (n : Nat) (index : Address) :=
  Active a s 768 n ∧
  Installed os.profile a.b m (bytes s.mem) (dataSlots a) ∧
  reg s 24 = index

def firstIndexLog (b : Buffers) : List Event :=
  [⟨b.entry+764,4,[(.read,b.connection+2184,8)]⟩]

theorem firstIndexScope (e : Loaded l a) : Scoped os.profile a.b (firstIndexLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 764)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2184,8)) (show reads os.profile a.b (a.b.connection+2184) 8 from .inl (g.connectionRead (i := 2184) (by decide))))) ?_
  exact .empty

theorem firstIndex (e : Loaded l a) (h : Active a s (controlEnd .streams) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (first : wordAt m (a.b.connection+2184) = index) :
    ∃ t, Path engine os.profile a.b (firstIndexLog a.b) s t ∧ AtIndex a t m n index := by
  have valid : (a.b.connection+2184).toNat+8 ≤ 2^64 :=
    subvalid e.geometry.state (e.geometry.connectionRead (i := 2184) (by decide))
  have data : s.mem.read64 (a.b.connection+2184) = index := by
    rw [Quic.TPWrite.ARM64.read_word _ _ valid]
    exact (bank.connectionWord e.geometry (d := 2184) (by decide)).trans first
  have p0 : s.pc = a.b.entry + 764 := h.pc
  have value : s.mem.read64 (reg s 19+2184) = index := by
    rw [h.connection]; exact data
  let u1 := inst764 s
  have r0 := at_inst764 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.connection];exact .inl (e.geometry.connectionRead (i := 2184) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+764,4,[(.read,reg s 19+2184,8)]⟩] s u1 at r0
  rw [h.connection] at r0
  have p1 : u1.pc = a.b.entry + 768 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  exact ⟨u1,r0,⟨h.frame,p1,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
    h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,bank,value⟩

end Quic.AppFrames.ARM64
