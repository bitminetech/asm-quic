import Proofs.QuicOnAckGrowthLink

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written subvalid subinside)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.CCAcked (windowOffset thresholdOffset recoveryOffset updatesWindow)

structure GrowthInput where
  prior : CCAcked.CongestionState
  sent : Address
  size : Address
  underused : Address

def growthInput (b : Buffers) (m : Bytes) (row : Receipt) (f : Address) : GrowthInput :=
  ⟨CCAcked.snapshot (wordAt m) (growthPtr b),row.time,row.info &&& 65535,f⟩

def GrowthInput.apply {M : Type} (write : M → Address → M) (m : M) (x : GrowthInput) :=
  if x.underused = 0 then
    if updatesWindow x.prior x.sent x.size then
      write m (CCAcked.transition x.prior x.sent x.size).state.window
    else m
  else m

def growthEffect (b : Buffers) (m : Bytes) (row : Receipt) (f : Address) :=
  (growthInput b m row f).apply (fun u => written u (growthPtr b)) m

variable {p : Profile} {b : Buffers} {m t : Bytes} {row : Receipt} {f : Address}
  {slots : List (Nat × Address)}

theorem growthLift {M : Type} (write : M → Address → M) (rel : M → Bytes → Prop)
    (x : GrowthInput) {s : M} (init : rel s m)
    (store : ∀ v, rel (write s v) (written m (growthPtr b) v)) :
    rel (x.apply write s) (x.apply (fun u => written u (growthPtr b)) m) := by
  unfold GrowthInput.apply
  split
  · split
    · exact store _
    · exact init
  exact init

theorem Geometry.windowHit (g : Geometry p b) : inside b.state (growthPtr b) 8 :=
  g.connHit (d := 2232) (by decide) (by decide)

theorem growthReads (g : Geometry p b)
    (bank : Installed p b m t (growthSlots p row slots))
    (flag : (underusedSlot p,f) ∈ slots) (read : Address → Address)
    (eq : ∀ v, (Region.mk v 8).Valid → read v = wordAt t v) :
    GrowthInput.mk (CCAcked.snapshot read (growthPtr b)) (read (sentPtr p b))
      (read (sizePtr p b)) (read (underusedPtr p b)) = growthInput b m row f := by
  have field (d : Nat) (fit : d+8 ≤ 24) :
      read (growthPtr b + BitVec.ofNat 64 d) = wordAt m (growthPtr b + BitVec.ofNat 64 d) := by
    have hit := subinside g.growthHit (inside_offset g.growthState.2 fit (by decide))
    exact (eq _ (subvalid g.state hit)).trans (bank.stateWord g hit)
  have sent : read (sentPtr p b) = row.time :=
    (eq _ g.growthSent.2).trans (bank.value _ _ (.tail _ (.head _)))
  have size : read (sizePtr p b) = row.info &&& 65535 :=
    (eq _ g.growthSize.2).trans (bank.value _ _ (.head _))
  have seen : read (underusedPtr p b) = f :=
    (eq _ g.growthUnderused.2).trans (bank.value _ _ (.tail _ (.tail _ flag)))
  unfold growthInput CCAcked.snapshot
  rw [sent,size,seen]
  change GrowthInput.mk ⟨read (growthPtr b+BitVec.ofNat 64 0),read (growthPtr b+BitVec.ofNat 64 8),
    read (growthPtr b+BitVec.ofNat 64 16)⟩ _ _ _ = _
  rw [field 0 (by decide),field 8 (by decide),field 16 (by decide)]
  rfl

end Quic.OnAck.Registered
