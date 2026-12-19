import Expected.QuicFrameNewCidPublic
import Proofs.QuicFrameNewCidAdmission

namespace Quic.FrameNewCid.Registered

/-- Control state when the read-only admission checks end. -/
inductive Intent where
  | protocol
  | limit
  | keep (pending : Nat)
  | removeCurrent
  | removeSpare
  | fillSpare

def Intent.result (c : Controls) (h : Prefix) (intent : Intent) : Decision :=
  let f := max c.floor h.prior
  match intent with
  | .protocol => .reject 10
  | .limit => .reject 9
  | .keep q => .accept f q .keep
  | .removeCurrent =>
    .accept f c.inUse (if c.extra = absent then .installCurrent
      else if h.seq = c.extra then .promote else .promoteAndFill)
  | .removeSpare =>
    .accept f c.extra (if h.seq = c.inUse then .clearSpare else .installSpare)
  | .fillSpare => .accept f c.queued .installSpare

def queueIntent (c : Controls) (id : Nat) (ok : Intent) :=
  if c.queued = absent ∨ c.queued = id then ok else .limit

def reuseIntent (c : Controls) (h : Prefix) : Intent :=
  if h.seq = c.inUse ∨ h.seq = c.extra then .keep c.queued
  else if c.extra = absent then .fillSpare else .limit

def liveIntent (c : Controls) (h : Prefix) : Intent :=
  if c.extra < max c.floor h.prior then queueIntent c c.extra .removeSpare
  else reuseIntent c h

def admitIntent (c : Controls) (h : Prefix) : Intent :=
  if c.inUse < max c.floor h.prior then
    if c.extra < max c.floor h.prior then .limit
    else queueIntent c c.inUse .removeCurrent
  else liveIntent c h

def seqIntent (c : Controls) (h : Prefix) : Intent :=
  if h.seq < max c.floor h.prior then queueIntent c h.seq (.keep h.seq)
  else admitIntent c h

def intent (c : Controls) (h : Prefix) : Intent :=
  if c.length = 0 then .protocol else seqIntent c h

theorem intent_result (c : Controls) (h : Prefix) :
    (intent c h).result c h = decideFrame c h.seq h.prior := by
  unfold intent decideFrame
  dsimp only
  split
  · rfl
  unfold seqIntent
  split
  · unfold queueIntent retire
    split <;> rfl
  unfold admitIntent
  split
  · split
    · rfl
    unfold queueIntent retire
    by_cases a : c.extra = absent
    · simp only [if_pos a]; split <;> simp [Intent.result,a]
    by_cases b : h.seq = c.extra
    · simp only [if_neg a,if_pos b]; split <;> simp [Intent.result,a,b]
    simp only [if_neg a,if_neg b]; split <;> simp [Intent.result,a,b]
  unfold liveIntent
  split
  · unfold queueIntent retire
    split <;> rfl
  unfold reuseIntent
  split
  · rfl
  split <;> rfl

end Quic.FrameNewCid.Registered
