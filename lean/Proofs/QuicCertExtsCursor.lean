import Proofs.QuicCertExtsParts

namespace Quic.CertExts
open EthLib.Serialization
open EthLib.Networking.Libp2p.Tls

theorem next_end (i : ByteArray) (lim : i.size ≤ 2048) : next i i.size = none := by
  cases eq : next i i.size with
  | none => rfl
  | some h =>
    have b := next_bounds lim eq
    omega

theorem siblings_empty {i : ByteArray} {p : Nat} (lim : i.size ≤ 2048)
    (le : p ≤ i.size) : siblings i p = some [] ↔ p = i.size := by
  rcases Nat.eq_or_lt_of_le le with last | lt
  · simp [last,siblings_end]
  rw [siblings_step i p lim lt]
  cases next i p with
  | none => simp [Nat.ne_of_lt lt]
  | some h => cases siblings i h.stop <;> simp [Nat.ne_of_lt lt]

theorem take_first {α : Type} (i : ByteArray) (p : Nat)
    (lim : i.size ≤ 2048) (le : p ≤ i.size)
    (f : List Der.Value → Option α) (empty : f [] = none) :
    (siblings i p).bind f = (next i p).bind fun h =>
      (siblings i h.stop).bind fun rest => f (h.value i :: rest) := by
  rcases Nat.eq_or_lt_of_le le with last | lt
  · rw [last,siblings_end,next_end _ lim]
    exact empty
  rw [siblings_step i p lim lt]
  cases next i p with
  | none => rfl
  | some h => simp only [Option.bind_some]; cases siblings i h.stop <;> rfl

def dataField (o : Der.Value) (b : Bool) (i : ByteArray) (p : Nat) : Option Extension :=
  (next i p).bind fun h =>
    if h.tag = 4 ∧ h.stop = i.size then
      some ⟨o.content,b,(h.value i).content⟩ else none

def onlyData (o : Der.Value) (b : Bool) : List Der.Value → Option Extension
  | [d] => if d.tag = 4 then some ⟨o.content,b,d.content⟩ else none
  | _ => none

theorem onlyData_eq (o : Der.Value) (b : Bool) (i : ByteArray) (p : Nat)
    (lim : i.size ≤ 2048) (le : p ≤ i.size) :
    (siblings i p).bind (onlyData o b) = dataField o b i p := by
  rw [take_first i p lim le _ rfl,dataField]
  cases eq : next i p with
  | none => rfl
  | some h =>
    have hb := next_bounds lim eq
    simp only [Option.bind_some]
    have stop := siblings_empty lim hb.2.2.2
    cases tail : siblings i h.stop with
    | none =>
      have ne : h.stop ≠ i.size := fun e => by rw [stop.mpr e] at tail; cases tail
      simp [ne]
    | some xs =>
      cases xs with
      | nil =>
        have last := stop.mp tail
        simp [onlyData,last,Der.Header.value]
      | cons x xs =>
        have ne : h.stop ≠ i.size := fun e => by rw [stop.mpr e] at tail; cases tail
        simp [ne,onlyData]

def afterOID (o : Der.Value) (i : ByteArray) (p : Nat) : Option Extension :=
  if oidOK o then
    (next i p).bind fun h =>
      if h.tag = 1 then
        if criticalOK (h.value i) then dataField o true i h.stop else none
      else if h.tag = 4 ∧ h.stop = i.size then some ⟨o.content,false,(h.value i).content⟩
      else none
  else none

private theorem parts_head (o v : Der.Value) (xs : List Der.Value) :
    parts (o :: v :: xs) =
      if oidOK o then
        if v.tag = 1 then
          if criticalOK v then onlyData o true xs else none
        else onlyData o false (v :: xs)
      else none := by
  by_cases ok : oidOK o
  · by_cases t : v.tag = 1
    · by_cases c : criticalOK v <;>
        match xs with
        | [] | [_] | _ :: _ :: _ => simp [parts,onlyData,ok,t,c]
    · have nc : ¬criticalOK v := fun h => t h.1
      match xs with
      | [] | [_] | _ :: _ :: _ => simp [parts,onlyData,ok,t,nc]
  · match xs with
    | [] | [_] | _ :: _ :: _ => simp [parts,ok]

theorem afterOID_eq (o : Der.Value) (i : ByteArray) (p : Nat)
    (lim : i.size ≤ 2048) (le : p ≤ i.size) :
    ((siblings i p).bind fun xs => parts (o :: xs)) = afterOID o i p := by
  have bare := onlyData_eq o false i p lim le
  rw [take_first i p lim le _ rfl,dataField] at bare
  rw [take_first i p lim le _ rfl,afterOID]
  cases e : next i p with
  | none => simp
  | some h =>
    rw [e] at bare
    have hb := next_bounds lim e
    have flag := onlyData_eq o true i h.stop lim hb.2.2.2
    simp only [Option.bind_some,parts_head,show (h.value i).tag = h.tag from rfl]
    by_cases ok : oidOK o
    · simp only [ok,if_true]
      by_cases t : h.tag = 1
      · simp only [t,if_true]
        by_cases c : criticalOK (h.value i)
        · simp only [c,if_true]
          exact flag
        · simp only [c,if_false]
          cases siblings i h.stop <;> rfl
      · simp only [t,if_false]
        exact bare
    · simp only [ok]
      cases siblings i h.stop <;> rfl

def parseItem (v : Der.Value) : Option Extension :=
  if v.tag = 0x30 then
    (next v.content 0).bind fun o => afterOID (o.value v.content) v.content o.stop
  else none

theorem parseItem_eq (v : Der.Value) (lim : v.content.size ≤ 2048) :
    (readExtension v).toOption = parseItem v := by
  rw [extension_eq,parseItem,take_first _ _ lim (Nat.zero_le _) _ rfl]
  cases e : next v.content 0 with
  | none => rfl
  | some h =>
    have b := next_bounds lim e
    simp only [Option.bind_some,afterOID_eq _ _ _ lim b.2.2.2]

end Quic.CertExts
