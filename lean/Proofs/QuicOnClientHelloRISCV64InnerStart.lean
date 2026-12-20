import Proofs.QuicOnClientHelloRISCV64InnerOpen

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

def absentLog (kind : ListHeader) (b : Buffers) :=
  match kind with
  | .versions => shortVersionsLog b
  | .groups => shortGroupsLog b
  | .shares => shortSharesLog b

def lengthLog (kind : ListHeader) (b : Buffers) (cur : Address) (α : Type) : PrefixLog α :=
  match kind with
  | .versions => versionsLengthLog b cur α
  | .groups => groupsLengthLog b cur α
  | .shares => sharesLengthLog b cur α

def fitLog (kind : ListHeader) (b : Buffers) :=
  match kind with
  | .versions => versionsFitLog b
  | .groups => groupsFitLog b
  | .shares => sharesFitLog b

def startLog (kind : ListHeader) (b : Buffers) (cur : Address) (xs : Wire) (α : Type) : PrefixLog α :=
  match kind.sizeField xs with
  | none => (absentLog kind b).map Observation.step
  | some (n,tail) =>
    (lengthLog kind b cur α ++ (fitLog kind b).map Observation.step) ++
      (if n = tail.length then []
       else (decodeRejectLog b).map Observation.step)

def Started (kind : ListHeader) (l : Load .linuxRV) (a : Invocation) (t : RAMMachine)
    (cur : Address) (xs ys : Wire) (q : Offers) (mark : Address) : Option Wire → Prop
  | none => Rejected a t malformed
  | some tail => EntriesAt l a t (loopPC kind) (cur + kind.width) (endOf cur xs) tail ys q mark

theorem readSize (kind : ListHeader) (e : Loaded l a) (z : DecoderImage a) (y : Octet.DecoderImage a)
    (rest : Children RAMMachine) {tail : Wire}
    (h : PayloadAt l a s (handlerOffset kind.tag) cur xs ys q mark kind.tag)
    (field : kind.sizeField xs = some (n,tail)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (lengthLog kind a.b cur rest.Log) s t ∧
      ValueAt l a t (fitPC kind) (cur + kind.width) (endOf cur xs) tail ys q mark n := by
  cases kind with
  | versions => exact readVersionsLength e y rest h field
  | groups => exact readGroupsLength e z rest h field
  | shares => exact readSharesLength e z rest h field

theorem compareSize (kind : ListHeader) (e : Loaded l a) (room : a.b.lengthRoom) (c : Children RAMMachine)
    (h : ValueAt l a s (fitPC kind) cur last xs ys q mark n) :
    ∃ t, Route engine .linuxRV a.b c ((fitLog kind a.b).map Observation.step) s t ∧
      (if n = xs.length then Checked l a t (endPC kind) cur last xs ys q mark
       else ScanAt l a t 1412 q mark) := by
  cases kind with
  | versions => exact versionsFit e room c h
  | groups => exact groupsFit e room c h
  | shares => exact sharesFit e room c h

theorem startEntries (kind : ListHeader) (e : Loaded l a) (room : a.b.lengthRoom)
    (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children RAMMachine)
    (h : PayloadAt l a s (handlerOffset kind.tag) cur xs ys q mark kind.tag) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (startLog kind a.b cur xs rest.Log) s t ∧
      Started kind l a t cur xs ys q mark (exactList kind.sizeField xs) := by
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

theorem startCost {α : Type} (kind : ListHeader) (b : Buffers) (cur : Address)
    (xs : Wire) (count : α → Nat) :
    cost (wordCharge (octetCharge count)) (startLog kind b cur xs α) ≤ 128 := by
  unfold startLog
  split
  · rw [costSteps]
    cases kind <;> exact Nat.le_of_ble_eq_true rfl
  · split <;> cases kind <;>
      simp only [lengthLog,versionsLengthLog,groupsLengthLog,sharesLengthLog,safeLog,
        fieldLog,decodeLog,Octet.fieldLog,Octet.decodeLog,costAppend,costSteps,costNested,
        wordCharge,octetCharge] <;> exact Nat.le_of_ble_eq_true rfl

end Quic.OnClientHello.RISCV64.Inner
