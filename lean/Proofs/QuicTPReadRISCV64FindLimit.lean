import Proofs.QuicTPReadRISCV64LimitSelect

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def tests : List LimitTest :=
  [.idle,.udp,.maxData,.localStream,.remoteStream,.streams,.uniStreams,.exponent,.delay,.cidLimit]

def testEntry : List LimitTest → Nat
  | [] => 872
  | j :: _ => limitFrom j

def adjacent : List LimitTest → Prop
  | [] => True
  | j :: js => limitNext j = testEntry js ∧ adjacent js

theorem testLayout : adjacent tests := by
  simp only [tests,adjacent]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def destination (key : Nat) : List LimitTest → Nat
  | [] => 872
  | j :: js => if key ≠ j.key then destination key js else limitHit j

def casesLog (b : Buffers) (key : Nat) : List LimitTest → List Event
  | [] => []
  | j :: js => limitLog j b ++ if key ≠ j.key then casesLog b key js else []

theorem casesLength (b : Buffers) (key : Nat) (js : List LimitTest) :
    (casesLog b key js).length ≤ 2 * js.length := by
  induction js with
  | nil => simp [casesLog]
  | cons j js ih =>
    rw [casesLog,List.length_append,List.length_cons]
    have size : (limitLog j b).length = 2 := rfl
    split
    · omega
    · rw [List.length_nil];omega

theorem testList (js : List LimitTest) (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s (testEntry js) cur wire q)
    (data : Scalar a s key last n) (known : key ≤ 16) (layout : adjacent js) :
    ∃ t, Route engine .linuxRV a.b c ((casesLog a.b key js).map Observation.step) s t ∧
      LoopAt l a t (destination key js) cur wire q ∧ Scalar a t key last n := by
  induction js generalizing s with
  | nil => exact ⟨s,.block (.nil s) Scoped.empty,h,data⟩
  | cons j js ih =>
    obtain ⟨u,path,stage,info⟩ := limitCase j e c h data known
    rw [casesLog,destination]
    by_cases miss : key ≠ j.key
    · rw [if_pos miss,layout.1] at stage
      obtain ⟨t,r,finish,kept⟩ := ih stage info layout.2
      rw [if_pos miss,if_pos miss,List.map_append]
      exact ⟨t,path.append r,finish,kept⟩
    · rw [if_neg miss] at stage
      rw [if_neg miss,if_neg miss,List.append_nil]
      exact ⟨u,path,stage,info⟩

def findLog (b : Buffers) (key : Nat) : List Event :=
  casesLog b key tests

theorem findLength (b : Buffers) (key : Nat) :
    (findLog b key).length ≤ 21 := by
  have hi : (casesLog b key tests).length ≤ 20 := casesLength b key tests
  rw [findLog]
  omega

theorem findLimit (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 396 cur wire q) (args : IntegerArgs a s key last)
    (val : HasWord s 11 (BitVec.ofNat 64 n.val)) (known : key ≤ 16) :
    ∃ t, Route engine .linuxRV a.b c ((findLog a.b key).map Observation.step) s t ∧
      LoopAt l a t (destination key tests) cur wire q ∧ Scalar a t key last n := by
  exact testList tests e c h ⟨args,val⟩ known testLayout

end Quic.TPRead.RISCV64
