import Proofs.QuicSendVNKeyBounds
import Proofs.QuicActionMemory

namespace Quic.SendVN
open Quic.Baseline
open Quic.Action.Registered (overwrite insideOverwrite outsideOverwrite inBounds addressNat)

variable {l : Layout} {p : Pointers} {sf valid : Address → Prop}
variable {rd wr next : Words} {m t u : View} {i j k n : Nat} {a : Address}

def nonceByte (m : View) (rd : Words) (p : Pointers) :=
  ((Quic.Random.draw (collect m (p.node+224) 32) (rd (p.node+256)) 1).1.headD 0)

def advanced (m : View) (rd : Words) (p : Pointers) : View :=
  overwrite m ⟨p.node+256,8⟩ (fun i => (rd (p.node+256)+1).extractLsb' (8*i) 8)

def away (p : Pointers) (sf : Address → Prop) (a : Address) :=
  sf a ∧ Outside a (p.node+256) 8

theorem Slot.away (h : Slot l p sf valid) : Slot l p (Quic.SendVN.away p sf) valid := by
  refine ⟨h.fit,h.length,h.low,h.high,h.start,h.aligned,⟨h.bytes.bound,?_⟩,h.before,⟨h.count.bound,?_⟩⟩
  · intro a ha
    have x := h.bytes.allowedAt _ ha
    exact ⟨⟨x.1,x.2.1⟩,x.2⟩
  · intro a ha
    have x := h.count.allowedAt _ ha
    exact ⟨⟨x.1,x.2.1⟩,x.2⟩

theorem sameWord (left : LittleEndian rd m) (right : LittleEndian wr t)
    (eq : ∀ i < 8, m (offset a i) = t (offset a i)) :
    rd a = wr a := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  have hi : bit / 8 < 8 := by omega
  have lo : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit%8))
    ((left a _ hi).trans ((eq _ hi).trans (right a _ hi).symm))
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb'] at octet
  simpa only [lo,decide_true,Bool.true_and,show 8*(bit/8)+bit%8 = bit by omega] using octet

theorem Geometry.counterByte (g : Geometry rd p l sf valid) (slot : Slot l p sf valid)
    (hi : i < 8) : sf (offset (p.node+256) i) ∧
    Outside (offset (p.node+256) i) (l.actions+16) 8 ∧
    Outside (offset (p.node+256) i) l.slot l.size := by
  have hit := g.node.word 256 (by decide) i hi
  refine ⟨hit.1,?_⟩
  have sep : Outside (offset (p.node+256) i) l.actions l.extent := hit.2.1
  have lim := g.queue.bound
  have room : l.used+l.size ≤ l.extent := slot.fit
  have := slot.start
  have := g.used
  have cnt : (l.actions+16).toNat = l.actions.toNat+16 :=
    addressNat (base:=l.actions) (i:=16) (by omega)
  unfold Outside at sep ⊢
  omega

theorem initialDraw (g : Geometry rd p l sf valid) (slot : Slot l p sf valid)
    (r : Reserved l m t sf) (left : LittleEndian rd m) (right : LittleEndian wr t)
    (unchanged : ∀ a, Clear p l sf a → t a = m a) :
    collect t (p.node+224) 32 = collect m (p.node+224) 32 ∧ wr (p.node+256) = rd (p.node+256) := by
  refine ⟨transferred (fun _ hi => unchanged _ (g.keyFree hi)),sameWord right left ?_⟩
  intro i hi
  obtain ⟨a,b,c⟩ := g.counterByte slot hi
  exact r.frame _ a b c

theorem afterDraw (g : Geometry rd p l sf valid) (slot : Slot l p sf valid)
    (r : Reserved l m t sf) (head : Prefix l p m t) (endian : LittleEndian next u)
    (initial : collect t (p.node+224) 32 = collect m (p.node+224) 32 ∧ wr (p.node+256) = rd (p.node+256))
    (result : Quic.Random.Effect t u wr next (p.node+224) (l.slot+64) 1)
    (same : Changed (away p sf) (offset l.slot 64) 1 t u) :
    Reserved l (advanced m rd p) u sf ∧ Prefix l p m u ∧
      UInt8.ofBitVec (u (l.slot+64)) = nonceByte m rd p := by
  unfold Quic.Random.Effect at result
  dsimp only at result
  rw [initial.1,BitVec.add_assoc,show (224+32 : Address) = 256 by decide,initial.2] at result
  have inc : next (p.node+256) = rd (p.node+256)+1 :=
    result.2.1.trans (Quic.Random.exactDraw _ _ 1).2
  have r' : Reserved l m t (away p sf) :=
    ⟨r.room,r.count,r.length,r.kind,r.padding,fun a h => r.frame a h.1⟩
  have kept := r'.update slot.away (by decide : 16 ≤ 64) (by unfold Layout.bodyEnd packetSize;omega : 64+1 ≤ l.bodyEnd) same
  have low := slot.low
  refine ⟨⟨kept.room,kept.count,kept.length,kept.kind,kept.padding,?_⟩,
    head.update slot.away (by decide : 64 ≤ 64) (by omega : 64+1 ≤ l.size) same,?_⟩
  · intro a free count body
    unfold advanced
    have valid : (Region.mk (p.node+256) 8).Valid := by
      unfold Region.Valid
      dsimp only
      rw [g.ctrNat];exact g.node.bound
    by_cases ha : (Region.mk (p.node+256) 8).Contains a
    · obtain ⟨i,hi,rfl⟩ := inBounds valid ha
      rw [insideOverwrite valid hi,← inc]
      exact (endian _ i hi).symm
    · rw [outsideOverwrite ha]
      exact kept.frame a ⟨free,by unfold Region.Contains at ha;dsimp only at ha;unfold Outside;omega⟩ count body
  · unfold nonceByte
    rw [← result.1,first _ _ 0]
    rfl

end Quic.SendVN
