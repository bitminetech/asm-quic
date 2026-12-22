import Proofs.QuicNextRxKeysMemory
import Expected.QuicNextRxKeysRegistered
import Proofs.QuicPut24Contract

namespace Quic.NextRxKeys.Registered
open Quic.Baseline Quic.Put24.Contract

open Quic.HkdfExtract (Addr within)

open Quic.ExpandLabel (Span collect_size)

open Quic.DeriveKeys (pos)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

open Quic.CrxTouches.Registered (read64)
open Quic.HkdfExtract (atByte)
theorem wordSame {m t : Quic.ExpandLabel.Reader} {a : Addr} (h : ∀ i < 8, t (atByte a i) = m (atByte a i)) : read64 t a = read64 m a := by
  unfold read64
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons,List.foldl_nil]
  unfold atByte at h
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]


theorem samples (m : Model) (geo : PlacementOK m) : Samples m := by
  intro r b
  let pool := (child m.profile).literals
  let ku := (linkMap m.profile).literal
  obtain ⟨far,fit,_,_,_,_,_,_,before,last,ok,dep⟩ := geo
  change 131072 + m.depth ≤ pool.toNat at far
  change pool.toNat + 22 ≤ 2^64 at fit
  change pool.toNat + 22 ≤ (linkMap m.profile).entry.toNat at before
  change _ ≤ ku.toNat at last
  change ku.toNat + 7 ≤ 2^64 at ok
  have sep : pool.toNat + 22 ≤ ku.toNat := by omega
  have control (v : BitVec 8) : role (sample m) (reader m r v) = (if r then 1 else 0) := by
    refine Eq.trans (wordSame (m:=roleByte r) (a:=0x10010) ?_) ?_
    · intro i hi
      have loc := pos (a:=0x10010) (n:=8) (by decide) hi
      change _ = 65552 + i at loc
      unfold reader
      rw [if_pos (by change _ < pool.toNat;omega),if_pos (by omega)]
    · cases r <;> decide +kernel
  have valid : Valid (input (sample m) (reader m r b)) := by
    simp only [Valid,input,control,collect_size]
    cases r <;> simp
  refine ⟨⟨?_,⟨ok,?_⟩,⟨fit,?_⟩,?_,?_⟩,?_,?_,control b,valid,length valid,?_⟩
  · refine ⟨by change 65536 + 1944 ≤ 2^64;decide,?_⟩
    intro x w q
    change within 0x10000 1944 x at w
    simp [within] at w q
    omega
  · intro a w g
    change within ku 7 a at w
    unfold within at w g
    change _ ∧ a.toNat < 131072 + m.depth at g
    omega
  · intro a w g
    change within pool 22 a at w
    unfold within at w g
    change _ ∧ a.toNat < 131072 + m.depth at g
    omega
  · intro a w
    have lo : 131072 ≤ scratch m ∧ scratch m + 32 ≤ 131072 + m.depth := by
      unfold scratch
      split <;> first | omega | split <;> omega
    change within (BitVec.ofNat 64 (scratch m)) 32 a at w
    unfold within at w ⊢
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at w
    change 131072 ≤ a.toNat ∧ a.toNat < 131072 + m.depth
    omega
  · intro a w
    change within 0x10768 48 a at w
    change ¬within pool 22 a ∧ ¬within ku 7 a
    simp only [within] at w ⊢
    change _ ∧ a.toNat < 67432 + 48 at w
    omega
  · let read : Quic.ExpandLabel.Reader := fun a => Quic.DeriveKeys.labels[a.toNat]!.toBitVec
    change Quic.ExpandLabel.collect (reader m r b) pool 22 = _
    refine Eq.trans (Quic.ExpandLabel.collect_eq (t:=read) (low:=0) ?_) (by decide +kernel)
    intro i hi
    unfold reader read
    rw [pos fit hi, pos (a:=0) (n:=22) (by decide) hi]
    rw [if_neg (by change ¬pool.toNat+i < pool.toNat;omega),if_pos (by change pool.toNat+i < ku.toNat;omega)]
    simp [pool]
  · let read : Quic.ExpandLabel.Reader := fun a => label[a.toNat]!.toBitVec
    change Quic.ExpandLabel.collect (reader m r b) ku 7 = _
    refine Eq.trans (Quic.ExpandLabel.collect_eq (t:=read) (low:=0) ?_) (by decide +kernel)
    intro i hi
    unfold reader read
    rw [pos ok hi, pos (a:=0) (n:=7) (by decide) hi]
    rw [if_neg (by change ¬ku.toNat+i < pool.toNat;omega),if_neg (by change ¬ku.toNat+i < ku.toNat;omega)]
    simp [ku]
  · intro eq
    have hd := congrArg List.head? eq
    have bad (a : Addr) (small : 65560 ≤ a.toNat ∧ a.toNat < 131072)
        (h : some (UInt8.ofBitVec (reader m r b a)) = some (UInt8.ofBitVec (reader m r (b+1) a))) : False := by
      have lt : a.toNat < (child m.profile).literals.toNat := by change a.toNat < pool.toNat;omega
      simp only [reader,if_pos lt,if_neg (Nat.not_lt.mpr small.1)] at h
      have no : b = b+1 := congrArg UInt8.toBitVec (Option.some.inj h)
      bv_omega
    simp only [peer,input,control] at hd
    have hdEq (a : Addr) (u : Quic.ExpandLabel.Reader) :
        (Quic.ExpandLabel.collect u a 32).head? = some (UInt8.ofBitVec (u a)) := by
      change some (UInt8.ofBitVec (u (a+0))) = _
      exact congrArg (fun x => some (UInt8.ofBitVec (u x))) (BitVec.add_zero a)
    cases r <;> simp only [Bool.false_eq_true,if_false,if_true,show (1 : Addr) ≠ 0 by decide,hdEq] at hd
    · exact bad 0x10748 (by decide) hd
    · exact bad 0x10728 (by decide) hd

theorem implement (m : Model) (geo : PlacementOK m)
    (sites : ∀ slide, Targets m (linkMap m.profile) slide)
    (limits : Limits m) (refl : ∀ s, m.visible s s) (pair : Paired m) : Equal (requirements m) := by
  have load : Relocated m := ⟨direct_target_after_slide _,sites⟩
  have total : Total m := by
    intro base s e
    obtain ⟨t,h,_⟩ := pair base s s e e (refl s)
    exact ⟨t,h⟩
  have timing : Timing m := by
    intro price base a b ea eb pub
    obtain ⟨t,h,k⟩ := pair base a b ea eb pub
    exact ⟨t,t,h,k,rfl⟩
  exact equal_of_evidence _ ⟨load,geo⟩ total ⟨limits,samples m geo⟩ total ⟨total,pair⟩ total total
    ⟨total,limits⟩ total ⟨total,limits⟩ pair ⟨pair,total⟩ timing ⟨load,total⟩

end Quic.NextRxKeys.Registered
