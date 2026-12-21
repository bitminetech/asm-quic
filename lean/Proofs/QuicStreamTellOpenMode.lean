import Proofs.QuicStreamTellGate
namespace Quic.StreamTell.Registered
open Quic.HeapAlloc (Bytes)

inductive OpenMode where
  | ordinary
  | assigned
  | peer
  | waitID
  deriving DecidableEq

def openMode (q : Request) (s : State) : OpenMode :=
  if flags s &&& 2 = 0 then .ordinary else
  if q.id ≠ -1 then .assigned else
  if flags s &&& 1 = 0 then .waitID else .peer

def OnEntry (q : Request) (s : State) : OpenMode → Prop
  | .ordinary => flags s &&& 2 = 0
  | .assigned => flags s &&& 2 ≠ 0 ∧ q.id ≠ -1
  | .peer => flags s &&& 2 ≠ 0 ∧ q.id = -1 ∧ flags s &&& 1 ≠ 0
  | .waitID => flags s &&& 2 ≠ 0 ∧ q.id = -1 ∧ flags s &&& 1 = 0

theorem selectMode (q : Request) (s : State) : OnEntry q s (openMode q s) := by
  unfold openMode
  split
  · unfold OnEntry;assumption
  split
  · exact ⟨by assumption,by assumption⟩
  all_goals
    split <;> unfold OnEntry <;> exact ⟨by assumption,Classical.byContradiction (by assumption),by assumption⟩

theorem modePublic {q q' : Request} {s s' : State}
    (input : q.mask = q'.mask) (status : s.mask = s'.mask) : openMode q s = openMode q' s' := by
  have id : q.id = q'.id := by exact (congrArg Request.id input : q.mask.id = q'.mask.id)
  have fl : flags s = flags s' := by exact (congrArg flags status : flags s.mask = flags s'.mask)
  rw [openMode,openMode,id,fl]

def Opening (k : OpenMode) := k = .assigned ∨ k = .peer

theorem entered {q : Request} {s : State} {k : OpenMode} (h : OnEntry q s k) (ok : Opening k) :
    reference q s = if room q s < 40 then s else
      receive q (setFlags (append s (.opened q.connection q.tag)) (flags s &&& ~~~2)) s.queue := by
  rcases ok with rfl|rfl
  · rw [reference,if_neg h.1,if_neg (fun x => h.2 x.1)]
  · rw [reference,if_neg h.1,if_neg (fun x => h.2.2 x.2)]

end Quic.StreamTell.Registered
