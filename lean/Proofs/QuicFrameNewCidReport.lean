import Proofs.QuicFrameNewCidCommitView
import Proofs.QuicFrameNewCidIndependence

namespace Quic.FrameNewCid.Registered

open Quic.HeapAlloc (Bytes readLE Write)
open Quic.StreamDropRx (readLE_bound readLE_succ readLE_agree)
open Quic.Put24.Contract (Profile)
open EthLib.Base.ByteOrder (toLE)

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {b : Buffers} {p : Profile} {m orig : Bytes}


set_option maxHeartbeats 350000
open Quic.Baseline
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (written)

variable {x y z : Bytes}

theorem Agree.trans {n : Nat} (a : Agree x y n) (d : Agree y z n) : Agree x z n :=
  fun i h => (a i h).trans (d i h)

theorem region_agree {r : Region} (valid : r.Valid)
    (same : ∀ v, r.Contains v → x v.toNat = y v.toNat) :
    Agree (view x r.base) (view y r.base) r.size := by
  intro i hi
  have eq := offset_nat valid (d := i) (w := 1) hi (by decide)
  have hit : r.Contains (r.base + BitVec.ofNat 64 i) := by
    unfold Region.Contains
    rw [eq]
    omega
  simpa only [eq,view] using same _ hit

theorem View.answer (g : Geometry p b) (v : View b x y) :
    Agree (view x b.output) (view y b.output) 16 :=
  region_agree g.answer fun a h => v a (.inr (.inr (.inl h)))

theorem View.arena (g : Geometry p b) (v : View b x y) :
    Agree (view x b.state) (view y b.state) b.extent :=
  region_agree g.arena fun a h => v a (.inr (.inl h))

theorem Agree.words {b : Buffers} (same : Agree (view x b.output) (view y b.output) 16) :
    answer b x = answer b y := by
  unfold answer
  apply Prod.ext
  · dsimp only
    exact readLE_agree fun i hi => same i (by omega)
  · dsimp only
    apply readLE_agree
    intro i hi
    simpa only [view,Nat.add_assoc] using same (8+i) (by omega)

theorem output_pos (g : Geometry p b) : (b.output+8).toNat = b.output.toNat+8 :=
  offset_nat (d := 8) (w := 8) g.answer (by change 8+8 ≤ 16;decide) (by decide)

theorem report_state (g : Geometry p b) (error next : Nat) :
    Agree (view (report b m error next) b.state) (view m b.state) b.extent := by
  apply region_agree (r := b.arena) g.arena
  intro a h
  have miss : ¬ b.answer.Contains a := g.stateSep _ (by simp) a h
  change ¬ (b.output.toNat ≤ a.toNat ∧ a.toNat < b.output.toNat+16) at miss
  simp only [report,written,Write.apply,output_pos g]
  rw [if_neg (by omega),if_neg (by omega)]

theorem writtenResult {v : Nat} (h : v < 2^64) (mem : Bytes) (out : Address) :
    readLE (written mem out (BitVec.ofNat 64 v)) out.toNat 8 = v := by
  have eq := Quic.StreamDropRx.read_write_eq mem ⟨out.toNat,8,(BitVec.ofNat 64 v).toNat⟩
  change readLE (written mem out (BitVec.ofNat 64 v)) out.toNat 8 =
    (BitVec.ofNat 64 v).toNat % 2^64 at eq
  rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt h]


theorem read_before (mem : Bytes) (v x w : Address) (hi : x.toNat+8 ≤ v.toNat) :
    readLE (written mem v w) x.toNat 8 = readLE mem x.toNat 8 := by
  apply readLE_agree
  intro i h
  unfold written Write.apply
  rw [if_neg (by simp only;omega)]

theorem report_words (g : Geometry p b) {error next : Nat}
    (he : error < 2^64) (hn : next < 2^64) :
    answer b (report b m error next) = (error,next) := by
  unfold answer report
  rw [read_before _ _ _ _ (by rw [output_pos g]; exact Nat.le_refl _),writtenResult he,
    ← output_pos g,writtenResult hn]

theorem report_value (g : Geometry p b) {error next : Nat}
    (he : error < 2^64) (hn : next < 2^64) (v : View b y (report b m error next)) :
    Agree (view y b.state) (view m b.state) b.extent ∧ answer b y = (error,next) :=
  ⟨(v.arena g).trans (report_state g error next),
    (Agree.words (b := b) (v.answer g)).trans (report_words g he hn)⟩

theorem report_bad (g : Geometry p b)
    (bad : parse b.stop (wire b.args (view x b.packet)) = none) (v : View b y x) :
    reported b x y 2 := by
  have parse' : parse b.args.stop (wire b.args (view x b.packet)) = none := bad
  simp only [reported,expected,reference,parse']
  exact ⟨rfl,by decide,v.arena g,fun h => absurd h (by decide),fun _ => ⟨v.arena g,v.answer g⟩⟩

theorem report_ok (g : Geometry p b) (h : Prefix) (seq : h.seq < 2^62)
    (fit : Fits h.seq h.prior h.cursor h.size b.stop)
    (ok : parse b.stop (wire b.args (view x b.packet)) = some (header b x h))
    (c : Controls) (hc : directory b x = c)
    (d : Decision) (eq : decideFrame c h.seq h.prior = d)
    (v : View b y (effect b x h d)) : reported b x y 0 := by
  have parse' : parse b.args.stop (wire b.args (view x b.packet)) = some (header b x h) := ok
  have result : expected b x = applyFrame (view x b.state) b.conn (header b x h) := by
    simp only [expected,reference,parse']
    rfl
  have bound : decisionBound d := by
    rw [← eq]
    exact decision_bound b x h seq fit c hc
  have dec : decideFrame (controls (view x b.state) b.conn)
      (header b x h).seq (header b x h).prior = d := by
    change decideFrame (directory b x) h.seq h.prior = d
    rw [hc,eq]
  have hn : h.cursor+1+h.size+16 < 2^64 := by
    have cap : 48 + b.stop < 2^64 := g.packetCap
    unfold Fits at fit
    omega
  simp only [reported,result,applyFrame,dec]
  cases d with
  | reject code =>
    have r := report_value g (error := code) (m := x) bound hn v
    exact ⟨rfl,show (0 : Nat) ≠ 1 by decide,r.1,fun _ => r.2,fun h => (h rfl).elim⟩
  | accept f q act =>
    change f < 2^64 ∧ q < 2^64 at bound
    have r := report_value g (error := 0) (m := saveDecision b (update b x h act) f q) (by decide) hn v
    rw [commit_view g h seq fit bound.1 bound.2 act] at r
    exact ⟨rfl,show (0 : Nat) ≠ 1 by decide,r.1,fun _ => r.2,fun h => (h rfl).elim⟩

end Quic.FrameNewCid.Registered
