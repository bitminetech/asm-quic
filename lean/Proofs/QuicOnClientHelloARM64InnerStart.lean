import Proofs.QuicOnClientHelloARM64InnerOpen

namespace Quic.OnClientHello.ARM64.Inner
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def absentLog (kind : ListHeader) (p : Profile) (b : Buffers) :=
  match kind with
  | .versions => shortVersionsLog p b
  | .groups => shortGroupsLog p b
  | .shares => shortSharesLog p b

def lengthLog (kind : ListHeader) (p : Profile) (b : Buffers) (cur : Address) (α : Type) : PrefixLog α :=
  match kind with
  | .versions => versionsLengthLog p b cur α
  | .groups => groupsLengthLog p b cur α
  | .shares => sharesLengthLog p b cur α

def fitLog (kind : ListHeader) (b : Buffers) :=
  match kind with
  | .versions => versionsFitLog b
  | .groups => groupsFitLog b
  | .shares => sharesFitLog b

def startLog (kind : ListHeader) (p : Profile) (b : Buffers) (cur : Address) (xs : Wire) (α : Type) : PrefixLog α :=
  match kind.sizeField xs with
  | none => (absentLog kind p b).map Observation.step
  | some (n,tail) =>
    (lengthLog kind p b cur α ++ (fitLog kind b).map Observation.step) ++
      (if n = tail.length then []
       else (decodeRejectLog p b).map Observation.step)

def Started (kind : ListHeader) (a : Invocation os) (t : Arm64.State)
    (cur : Address) (xs ys : Wire) (q : Offers) (mark : Address) : Option Wire → Prop
  | none => Rejected a t malformed
  | some tail => EntriesAt a t (loopPC kind) (cur + kind.width) (endOf cur xs) tail ys q mark

theorem readSize (kind : ListHeader) (e : Loaded l a) (z : DecoderImage a) (y : Octet.DecoderImage a)
    (rest : Children Arm64.State) {tail : Wire}
    (h : PayloadAt a s (handlerOffset kind.tag) cur xs ys q mark kind.tag)
    (field : kind.sizeField xs = some (n,tail)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (lengthLog kind os.profile a.b cur rest.Log) s t ∧
      ValueAt a t (fitPC kind) (cur + kind.width) (endOf cur xs) tail ys q mark n := by
  cases kind with
  | versions => exact readVersionsLength e y rest h field
  | groups => exact readGroupsLength e z rest h field
  | shares => exact readSharesLength e z rest h field

theorem compareSize (kind : ListHeader) (e : Loaded l a) (room : a.b.lengthRoom) (c : Children Arm64.State)
    (h : ValueAt a s (fitPC kind) cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((fitLog kind a.b).map Observation.step) s t ∧
      (if n = xs.length then Checked a t (endPC kind) cur last xs ys q mark
       else ScanAt a t 1972 q mark) := by
  cases kind with
  | versions => exact versionsFit e room c h
  | groups => exact groupsFit e room c h
  | shares => exact sharesFit e room c h

theorem startEntries (kind : ListHeader) (e : Loaded l a) (room : a.b.lengthRoom)
    (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children Arm64.State)
    (h : PayloadAt a s (handlerOffset kind.tag) cur xs ys q mark kind.tag) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (Octet.decodedChildren a rest))
      (startLog kind os.profile a.b cur xs rest.Log) s t ∧
      Started kind a t cur xs ys q mark (exactList kind.sizeField xs) := by
  let c := decodedChildren a (Octet.decodedChildren a rest)
  cases field : kind.sizeField xs with
  | none =>
    simp only [startLog,field,ListHeader.exactNone field,Started]
    cases kind with
    | versions => exact shortVersions e c h field
    | groups => exact shortGroups e c h field
    | shares => exact shortShares e c h field
  | some pair =>
    obtain ⟨len,tail⟩ := pair
    obtain ⟨u,pre,ready⟩ := readSize kind e z y rest h field
    obtain ⟨v,test,checked⟩ := compareSize kind e room c ready
    have run := pre.append test
    by_cases fits : len = tail.length
    · rw [if_pos fits] at checked
      simp only [startLog,field,ListHeader.exactSize field,if_pos fits,Started,List.append_nil]
      have pc : endPC kind = loopPC kind := by cases kind <;> rfl
      rw [pc] at checked
      exact ⟨v,run,checked⟩
    · rw [if_neg fits] at checked
      simp only [startLog,field,ListHeader.exactSize field,if_neg fits,Started]
      obtain ⟨t,post,done⟩ := decodeReject e c checked.exit checked.outside
      exact ⟨t,run.append post,done⟩

theorem startCost {α : Type} (kind : ListHeader) (p : Profile) (b : Buffers) (cur : Address)
    (xs : Wire) (count : α → Nat) :
    cost (wordCharge (octetCharge count)) (startLog kind p b cur xs α) ≤ 128 := by
  unfold startLog
  split
  · rw [costSteps]
    cases kind <;> exact Nat.le_of_ble_eq_true rfl
  · split <;> cases kind <;>
      simp only [lengthLog,versionsLengthLog,groupsLengthLog,sharesLengthLog,safeLog,
        fieldLog,decodeLog,Octet.fieldLog,Octet.decodeLog,costAppend,costSteps,costNested,
        wordCharge,octetCharge] <;> exact Nat.le_of_ble_eq_true rfl

end Quic.OnClientHello.ARM64.Inner
