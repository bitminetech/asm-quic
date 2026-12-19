import Proofs.QuicTPReadX86Field

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending} {xs y : Wire} {d : Invocation os} {k : Load os.profile}

theorem skipMany (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (rest : Children Cpu) (layout : a.b = d.b) {ctx ctx' : Context}
    (ext : Extensions wire xs) (pub : PublicWire ctx ctx' wire y)
    (left : LoopAt a s 108 cur wire q) (right : LoopAt d t 108 cur y q) :
    ∃ log : List (Observation (Sum (List Quic.Vget.TraceEvent) rest.Log)), ∃ u v ys, Extensions y ys ∧ PublicWire ctx ctx' xs ys ∧
      Route engine os.profile a.b (decodedChildren a rest) log s u ∧
      Route engine os.profile d.b (decodedChildren d rest) log t v ∧
      LoopAt a u 108 (cursorAt a.b xs) xs q ∧ LoopAt d v 108 (cursorAt a.b xs) ys q ∧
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
    have same : skipLog rest.Log os.profile a.b cur wire = skipLog rest.Log os.profile d.b cur y := by
      rw [skipLog,skipLog,fieldLog_public rest.Log os.profile a.b cur pub ok,layout]
    rw [← same] at r'
    refine ⟨_,t₁,t₂,ys,.skip step unknown ext,eq,r.append r₁,r'.append r₂,done,done',?_⟩
    intro charge
    erw [costAppend]
    have := bound charge
    have := budget charge
    have := field_bound ok
    omega

end Quic.TPRead.X86_64
