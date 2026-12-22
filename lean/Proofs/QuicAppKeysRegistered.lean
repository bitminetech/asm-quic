import Proofs.QuicAppKeysMemory
import Expected.QuicAppKeysRegistered
import Proofs.QuicPut24Contract

namespace Quic.AppKeys.Registered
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
  intro r b n hn
  let pool := (child m.profile).literals
  let lab := (linkMap m.profile).literal
  let ku := update m.profile
  obtain ⟨far,fit,_,_,_,_,_,_,before,last,sep,ok,dep⟩ := geo
  change 131072 + m.depth ≤ pool.toNat at far
  change pool.toNat + 22 ≤ 2^64 at fit
  change pool.toNat + 22 ≤ (linkMap m.profile).entry.toNat at before
  change _ ≤ lab.toNat at last
  change lab.toNat + 24 ≤ ku.toNat at sep
  change ku.toNat + 7 ≤ 2^64 at ok
  have gap : pool.toNat + 22 ≤ lab.toNat := by omega
  have labelFit : lab.toNat + 24 ≤ 2^64 := by omega
  have small (a : Addr) (k : Nat) (bound : a.toNat + k ≤ 131072) : Span 0x20000 m.depth a k := by
    refine ⟨by omega,?_⟩
    intro x w h
    unfold within at w h
    change 131072 ≤ x.toNat ∧ _ at h
    omega
  have large (a : Addr) (k : Nat) (bound : a.toNat + k ≤ 2^64)
      (above : pool.toNat ≤ a.toNat) : Span 0x20000 m.depth a k := by
    refine ⟨bound,?_⟩
    intro x w h
    unfold within at w h
    change _ ∧ x.toNat < 131072+m.depth at h
    omega
  have geometry : Buffers 0x20000 m.depth (sample m) := by
    refine ⟨small 0x10000 1944 (by decide),small 0x12000 8168 (by decide),
      large lab 24 labelFit (by omega),large pool 22 fit (by omega),large ku 7 ok (by omega),?_,?_⟩
    · intro a w h
      change within 0x12000 8168 a at w
      change within 0x10000 1944 a at h
      simp [within] at w h
      omega
    · intro a w
      have bound : a.toNat < 131072 := by
        unfold writable installed touches at w
        rcases w with (((h|x|y)|k)|z)
        · change within 0x12268 32 a at h
          simp [within] at h;omega
        · change within 0x10728 32 a at x
          simp [within] at x;omega
        · change within 0x10748 32 a at y
          simp [within] at y;omega
        · unfold Quic.InstallKeys.writable at k
          rw [flagAddr,keyAddr] at k
          change within 0x10538 8 a ∨ within 0x10648 96 a at k
          simp [within] at k;omega
        · change within 0x10768 48 a at z
          simp [within] at z;omega
      change ¬within lab 24 a ∧ ¬within pool 22 a ∧ ¬within ku 7 a
      unfold within
      omega
  have control (v : BitVec 8) : role (sample m) (reader m r v) = (if r then 1 else 0) := by
    refine Eq.trans (wordSame (m:=roleByte r) (a:=0x10010) ?_) ?_
    · intro i hi
      have loc := pos (a:=0x10010) (n:=8) (by decide) hi
      change _ = 65552 + i at loc
      unfold reader
      rw [if_pos (by change _ < pool.toNat;omega),if_pos (by omega)]
    · cases r <;> decide +kernel

  have valid : Valid (input (sample m) n (reader m r b)) := by
    cases r <;> simp [Valid,input,control,collect_size,Quic.MessageHash.payload,Quic.MessageHash.collect,hn]
  have room : 0x20000 ≤ scratch m ∧ scratch m + 32 ≤ 0x20000 + m.depth := by
    unfold scratch
    split <;> first | omega | split <;> omega
  have ans := correct valid
  refine ⟨geometry,room,⟨?_,?_,?_⟩,control b,valid,ans.2.2.2.1,ans.2.2.2.2.1,?_⟩
  · intro d
    let read : Quic.ExpandLabel.Reader := fun a => labels[a.toNat]!.toBitVec
    change Quic.ExpandLabel.collect (reader m r b) (atByte lab d.src) 12 = _
    refine Eq.trans (Quic.ExpandLabel.collect_eq (t:=read) (low:=atByte 0 d.src) ?_) ?_
    · intro i hi
      have bound : d.src+i < 24 := by cases d <;> simp [Side.src] <;> omega
      unfold reader read
      rw [Quic.HkdfExtract.plus,Quic.HkdfExtract.plus,pos labelFit bound,pos (a:=0) (n:=24) (by decide) bound]
      rw [if_neg (by change ¬lab.toNat+(d.src+i) < pool.toNat;omega),
        if_neg (by change ¬lab.toNat+(d.src+i) < lab.toNat;omega),
        if_pos (by change lab.toNat+(d.src+i) < ku.toNat;omega)]
      simp [lab]
    · cases d <;> unfold read <;> decide +kernel
  · let read : Quic.ExpandLabel.Reader := fun a => Quic.DeriveKeys.labels[a.toNat]!.toBitVec
    change Quic.ExpandLabel.collect (reader m r b) pool 22 = _
    refine Eq.trans (Quic.ExpandLabel.collect_eq (t:=read) (low:=0) ?_) (by decide +kernel)
    intro i hi
    unfold reader read
    rw [pos fit hi, pos (a:=0) (n:=22) (by decide) hi]
    rw [if_neg (by change ¬pool.toNat+i < pool.toNat;omega),if_pos (by change pool.toNat+i < lab.toNat;omega)]
    simp [pool]
  · let read : Quic.ExpandLabel.Reader := fun a => Quic.NextRxKeys.label[a.toNat]!.toBitVec
    change Quic.ExpandLabel.collect (reader m r b) ku 7 = _
    refine Eq.trans (Quic.ExpandLabel.collect_eq (t:=read) (low:=0) ?_) (by decide +kernel)
    intro i hi
    unfold reader read
    rw [pos ok hi, pos (a:=0) (n:=7) (by decide) hi]
    rw [if_neg (by change ¬ku.toNat+i < pool.toNat;omega),if_neg (by change ¬ku.toNat+i < lab.toNat;omega),
      if_neg (by change ¬ku.toNat+i < ku.toNat;omega)]
    simp [ku]
  · intro eq
    have hd := congrArg List.head? eq
    have bad (a : Addr) (small : 65560 ≤ a.toNat ∧ a.toNat < 131072)
        (h : some (UInt8.ofBitVec (reader m r b a)) = some (UInt8.ofBitVec (reader m r (b+1) a))) : False := by
      have lt : a.toNat < (child m.profile).literals.toNat := by change a.toNat < pool.toNat;omega
      simp only [reader,if_pos lt,if_neg (Nat.not_lt.mpr small.1)] at h
      have no : b = b+1 := congrArg UInt8.toBitVec (Option.some.inj h)
      bv_omega
    change (Quic.ExpandLabel.collect (reader m r b) 0x120b8 32).head? =
      (Quic.ExpandLabel.collect (reader m r (b+1)) 0x120b8 32).head? at hd
    exact bad 0x120b8 (by decide) hd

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

end Quic.AppKeys.Registered
