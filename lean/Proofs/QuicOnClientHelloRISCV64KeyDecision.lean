import Proofs.QuicOnClientHelloRISCV64KeyTail

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

open Quic.Put24.Contract (Profile)
variable {payload : Wire} {tag off bound : Nat}

def decisionLog (p : Profile) (b : Buffers) (q : Offers) (tag count : Nat) : List Event :=
  isFirstLog p b ++
    if tag = 29 then
      firstSizeLog p b ++ (if count = 32 then saveFirstLog b else [])
    else isSecondLog p b ++
      if tag = 23 then
        preferFirstLog p b ++
          if chosenGroup q = 29 then []
          else secondSizeLog p b ++ (if count = 65 then saveSecondLog b else [])
      else []

theorem keyDecision (e : Loaded l a) (c : Children RAMMachine)
    (h : GroupAt l a s 1100 cur last payload xs ys q mark tag)
    (pos : cur = a.b.start + BitVec.ofNat 64 off) (fits : ShareFits bound q.share) :
    ∃ t, Route engine .linuxRV a.b c
      ((decisionLog .linuxRV a.b q tag payload.length).map Observation.step) s t ∧
      KeyAt l a t 1152 cur last payload xs ys (chooseKey q tag off payload.length) mark := by
  obtain ⟨u,test,one⟩ := isFirst e c h
  rw [decisionLog,chooseCases fits]
  by_cases first : tag = 29
  · simp only [if_pos first] at one ⊢
    obtain ⟨v,len,two⟩ := firstSize e c one
    by_cases size : payload.length = 32
    · simp only [if_pos size,List.map_append] at two ⊢
      obtain ⟨t,work,endKey⟩ := saveFirst e c two pos
      exact ⟨t,test.append (len.append work),endKey⟩
    · simp only [if_neg size,List.append_nil,List.map_append] at two ⊢
      exact ⟨v,test.append len,two.data⟩
  · simp only [if_neg first] at one ⊢
    obtain ⟨v,test2,two⟩ := isSecond e c one
    by_cases second : tag = 23
    · simp only [if_pos second] at two ⊢
      obtain ⟨w,prior,three⟩ := preferFirst e c two
      by_cases best : chosenGroup q = 29
      · simp only [if_pos best,List.append_nil,List.map_append] at three ⊢
        exact ⟨w,test.append (test2.append prior),three.data⟩
      · simp only [if_neg best] at three ⊢
        obtain ⟨y,len,four⟩ := secondSize e c three
        by_cases size : payload.length = 65
        · simp only [if_pos size,List.map_append] at four ⊢
          obtain ⟨t,work,endKey⟩ := saveSecond e c four pos
          exact ⟨t,test.append (test2.append (prior.append (len.append work))),endKey⟩
        · simp only [if_neg size,List.append_nil,List.map_append] at four ⊢
          exact ⟨y,test.append (test2.append (prior.append len)),four.data⟩
    · simp only [if_neg second,List.append_nil,List.map_append] at two ⊢
      exact ⟨v,test.append test2,two.data⟩

def visitKeyLog (p : Profile) (b : Buffers) (cur : Address) (α : Type)
    (q : Offers) (tag count : Nat) :=
  ((keyReadLog p b cur α ++ (loadGroupLog b).map Observation.step) ++
    (decisionLog p b q tag count).map Observation.step) ++ (keyTailLog b).map Observation.step

theorem visitKey (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a)
    (rest : Children RAMMachine) {wire : Wire}
    (h : EntriesAt l a s (loopPC .shares) cur last wire ys q mark)
    (pos : cur = a.b.start + BitVec.ofNat 64 off) (fits : ShareFits off q.share)
    (read : OnEE.extension wire = some (tag,payload,xs)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (visitKeyLog .linuxRV a.b cur rest.Log q tag payload.length) s t ∧
      EntriesAt l a t (loopPC .shares) (endOf (cur+4) payload) last xs ys
        (chooseKey q tag (off+4) payload.length) mark := by
  obtain ⟨u,run,key,stored,small⟩ := readKey e room z rest h read
  obtain ⟨v,get,one⟩ := loadGroup e (decodedChildren a rest) key stored small
  have addr : cur+4 = a.b.start + BitVec.ofNat 64 (off+4) := by
    rw [pos,BitVec.add_assoc,BitVec.ofNat_add];rfl
  obtain ⟨w,select,done⟩ := keyDecision e (decodedChildren a rest) one addr fits
  obtain ⟨t,next,result⟩ := keyTail e (decodedChildren a rest) done
  exact ⟨t,((run.append get).append select).append next,result⟩

theorem visitKeyCost {α : Type} (p : Profile) (b : Buffers) (cur : Address)
    (q : Offers) (tag count : Nat) (charge : α → Nat) :
    cost (wordCharge charge) (visitKeyLog p b cur α q tag count) ≤ 128 := by
  have small : (decisionLog p b q tag count).length ≤ 12 := by
    unfold decisionLog
    repeat' first | split | exact Nat.le_of_ble_eq_true rfl
  simp only [visitKeyLog,keyReadLog,keyHeaderLog,beforeKeySizeLog,safeLog,
    fieldLog,decodeLog,costAppend,costSteps,costNested,wordCharge]
  have := elementCost .shares p b cur charge
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.le_refl _) small) _) (by
    apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right this _) _) _) _) _) _)
    exact Nat.le_of_ble_eq_true rfl)

end Quic.OnClientHello.RISCV64.Inner
