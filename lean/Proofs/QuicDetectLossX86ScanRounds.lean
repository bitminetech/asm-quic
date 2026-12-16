import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossX86RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RetireRun
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

variable {ack : Nat} {y : RetireEnv a d}

/-- A round includes the exact lookup and classification traces and, on
    loss, the retirement call with its nested history. -/
inductive ScanRound (a : Invocation os) (y : RetireEnv a d) (ack i : Nat) (s : Cpu) :
    Option RecordGone.X86_64.History → Cpu → Prop where
  | keep {item u v t}
      (atSlot : a.input.x.occupied[i]? = some item)
      (kept : retireSlot a.input.x item = false)
      (lead : Steps (buffers a).entry (recordSetup (buffers a) (connection a)) s u)
      (entry : RecordStart a u i)
      (lookup : RecordRun (d.load .record) u (recordTrace a) v)
      (process : Steps (buffers a).entry (slotTrace a i item ack) v t) :
      ScanRound a y ack i s none t
  | remove {item u v w b c t log}
      (atSlot : a.input.x.occupied[i]? = some item)
      (lost : retireSlot a.input.x item = true)
      (lead : Steps (buffers a).entry (recordSetup (buffers a) (connection a)) s u)
      (entry : RecordStart a u i)
      (lookup : RecordRun (d.load .record) u (recordTrace a) v)
      (process : Steps (buffers a).entry (slotTrace a i item ack) v w)
      (setup : Steps (buffers a).entry (retireSetup (buffers a)) w b)
      (child : RetireStart a b i item)
      (retirement : RetireRun y b log c)
      (back : Steps (buffers a).entry (retireBack (buffers a)) c t)
      (bound : log.count ≤ 160 + 6 * (2240 + 2448 * (buffers a).extent))
      (witness : RetireWitness a d b log c) :
      ScanRound a y ack i s (some log) t

inductive ScanRounds (a : Invocation os) (y : RetireEnv a d) (ack : Nat) :
    Nat → Cpu → List (Option RecordGone.X86_64.History) → Cpu → Prop where
  | stop (s) : ScanRounds a y ack a.input.x.occupied.length s [] s
  | step {i s u t log logs} (first : ScanRound a y ack i s log u)
      (rest : ScanRounds a y ack (i+1) u logs t) : ScanRounds a y ack i s (log::logs) t

theorem scan_round (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    (someAck : a.input.x.largestAcked = some ack)
    (lookup : RecordEnv a d) (code : RetireImage a d) (y : RetireEnv a d)
    (h : Scanning a s i 291) (more : i < a.input.x.occupied.length) :
    ∃ log t, ScanRound a y ack i s log t ∧ Scanning a t (i+1) 291 := by
  have atSlot := List.getElem?_eq_getElem more
  obtain ⟨u,v,w,start,hu,call,path,hw⟩ := slot_run e targets valid store lookup someAck atSlot h
  cases lost : retireSlot a.input.x a.input.x.occupied[i] with
  | false =>
    rw [if_neg (by simp [lost])] at hw
    exact ⟨_,w,.keep atSlot lost start hu call path,hw⟩
  | true =>
    rw [if_pos lost] at hw
    obtain ⟨b,c,t,log,setup,hb,run,back,ht,bound,witness⟩ := retire_run e targets valid store lost code y hw
    exact ⟨_,t,.remove atSlot lost start hu call path setup hb run back bound witness,ht⟩

theorem scan_rounds (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    (someAck : a.input.x.largestAcked = some ack)
    (lookup : RecordEnv a d) (code : RetireImage a d) (y : RetireEnv a d)
    (n : Nat) (left : i+n = a.input.x.occupied.length) (h : Scanning a s i 291) :
    ∃ logs t, ScanRounds a y ack i s logs t ∧ logs.length = n ∧
      Scanning a t a.input.x.occupied.length 291 := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at left
    subst i
    exact ⟨[],s,.stop s,rfl,h⟩
  | succ n ih =>
    obtain ⟨log,u,one,hu⟩ := scan_round e targets valid store someAck lookup code y h (by omega)
    obtain ⟨logs,t,rest,count,ht⟩ := ih (i := i+1) (by omega) hu
    exact ⟨_,t,.step one rest,by rw [List.length_cons,count],ht⟩

theorem scan_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    (someAck : a.input.x.largestAcked = some ack)
    (lookup : RecordEnv a d) (code : RetireImage a d) (y : RetireEnv a d)
    (h : ScanReady a s) :
    ∃ logs u t, ScanRounds a y ack 0 s logs u ∧ logs.length = a.input.x.occupied.length ∧
      Steps (buffers a).entry (scanTestTrace (buffers a) (connection a)) u t ∧
      Scanning a t a.input.x.occupied.length 636 := by
  obtain ⟨logs,u,run,count,hu⟩ := scan_rounds e targets valid store someAck lookup code y
    a.input.x.occupied.length (Nat.zero_add _) h.start
  obtain ⟨t,test,ht⟩ := scan_done e targets valid hu
  exact ⟨logs,u,t,run,count,test,ht⟩

end Quic.DetectLoss.Machine.X86_64
