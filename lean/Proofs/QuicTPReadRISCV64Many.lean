import Proofs.QuicTPReadRISCV64Field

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

variable {q : Pending} {xs y : Wire} {d : Invocation} {k : Load .linuxRV}

theorem skipMany (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (rest : Children RAMMachine) (layout : a.b = d.b) {ctx ctx' : Context}
    (ext : Extensions wire xs) (pub : PublicWire ctx ctx' wire y)
    (left : LoopAt l a s 66 cur wire q) (right : LoopAt k d t 66 cur y q) :
    ∃ log : List (Observation (Sum (List Quic.Vget.TraceEvent) rest.Log)), ∃ u v ys, Extensions y ys ∧ PublicWire ctx ctx' xs ys ∧
      Route engine .linuxRV a.b (decodedChildren a rest) log s u ∧
      Route engine .linuxRV d.b (decodedChildren d rest) log t v ∧
      LoopAt l a u 66 (cursorAt a.b xs) xs q ∧ LoopAt k d v 66 (cursorAt a.b xs) ys q ∧
      ∀ charge : rest.Log → Nat,
        cost (decoderCharge charge) log + 148 * xs.length ≤ 148 * wire.length := by
  induction ext generalizing y s t cur with
  | stop wire =>
    have addr := left.mem.unread.address
    rw [addr] at left right
    exact ⟨[],s,t,y,.stop _,pub,.block (.nil _) (by simp),.block (.nil _) (by simp),
      left,right,by intro charge;exact Nat.le_of_eq (Nat.zero_add _)⟩
  | @skip wire value mid suffix id ok unknown tail ih =>
    obtain ⟨other,mid',step,inputs⟩ := matching_field pub ok
    obtain ⟨u,r,h,_,bound⟩ := skipExtension e z rest left ok unknown
    obtain ⟨v,r',h',_,_⟩ := skipExtension f w rest right step unknown
    have cursor : cursorAt a.b mid = cursorAt d.b mid' := by
      rw [cursorAt,cursorAt,layout,inputs.size]
    rw [← cursor] at h'
    obtain ⟨log,t₁,t₂,ys,ext,eq,r₁,r₂,done,done',budget⟩ := ih inputs h h'
    have same : skipLog rest.Log a.b cur wire = skipLog rest.Log d.b cur y := by
      rw [skipLog,skipLog,fieldLog_public rest.Log a.b cur pub ok,layout]
    rw [← same] at r'
    refine ⟨_,t₁,t₂,ys,.skip step unknown ext,eq,r.append r₁,r'.append r₂,done,done',?_⟩
    intro charge
    erw [costAppend]
    have := bound charge
    have := budget charge
    have := field_bound ok
    omega

end Quic.TPRead.RISCV64
