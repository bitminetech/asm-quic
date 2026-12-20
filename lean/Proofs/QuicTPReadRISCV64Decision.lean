import Proofs.QuicTPReadRISCV64FinalID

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

def requiredLog (b : Buffers) (seen : List Nat) (server retry : Bool) :=
  guardLog b ++ initialLog b ++
    (if 15 ∈ seen then finalRoleLog b ++
      (if server = false then odcidLog b ++
        (if 0 ∈ seen then finalRetryLog b ++
          (if retry = false then [] else retryIDLog b)
        else [])
      else [])
    else [])

def readyToCommit (seen : List Nat) (server retry : Bool) : Bool :=
  seen.contains 15 && (server || (seen.contains 0 && (!retry || seen.contains 16)))

theorem requiredBound (b : Buffers) (seen : List Nat) (server retry : Bool) :
    (requiredLog b seen server retry).length ≤ 16 := by
  unfold requiredLog
  by_cases h : 15 ∈ seen <;> by_cases g : 0 ∈ seen <;> cases server <;> cases retry <;>
    simp [h,g,guardLog,initialLog,finalRoleLog,odcidLog,finalRetryLog,retryIDLog]

theorem required (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 66 cur [] q)
    {server retry : Bool} (role : (peerContext a).server = server) (flag : (peerContext a).retried = retry) :
    ∃ t, Route engine .linuxRV a.b c ((requiredLog a.b q.seen server retry).map Observation.step) s t ∧
      LoopAt l a t (if readyToCommit q.seen server retry then 928 else 1054) cur [] q := by
  obtain ⟨u,r0,h0⟩ := loopGuard e h c
  change LoopAt l a u 876 cur [] q at h0
  obtain ⟨w,r1,h1⟩ := initialGuard e h0 c
  have first := r0.append r1
  by_cases has : 15 ∈ q.seen
  · rw [if_pos has] at h1
    obtain ⟨x,r2,h2⟩ := finalRoleCheck e c h1
    unfold peerContext at role flag
    rw [role] at h2
    cases server with
    | true =>
      refine ⟨x,?_,?_⟩
      · simp only [requiredLog,if_pos has,Bool.true_eq_false,if_false,List.append_nil,List.map_append]
        exact first.append r2
      · simpa [readyToCommit,has] using h2
    | false =>
      rw [if_pos rfl] at h2
      obtain ⟨z,r3,h3⟩ := odcidGuard e h2 c
      by_cases original : 0 ∈ q.seen
      · rw [if_pos original] at h3
        obtain ⟨y,r4,h4⟩ := finalRetryCheck e c h3
        rw [flag] at h4
        cases retry with
        | false =>
          refine ⟨y,?_,?_⟩
          · simp only [requiredLog,if_pos has,if_true,if_pos original,List.append_nil,List.map_append]
            exact first.append (r2.append (r3.append r4))
          · simpa [readyToCommit,has,original] using h4
        | true =>
          simp only [Bool.true_eq_false,if_false] at h4
          obtain ⟨t,r5,h5⟩ := retryIDGuard e h4 c
          refine ⟨t,?_,?_⟩
          · simp only [requiredLog,if_pos has,if_true,if_pos original,Bool.true_eq_false,if_false,List.map_append]
            exact first.append (r2.append (r3.append (r4.append r5)))
          · simpa [readyToCommit,has,original] using h5
      · refine ⟨z,?_,?_⟩
        · simp only [requiredLog,if_pos has,if_true,if_neg original,List.append_nil,List.map_append]
          exact first.append (r2.append r3)
        · simpa [readyToCommit,has,original] using h3
  · refine ⟨w,?_,?_⟩
    · simp only [requiredLog,if_neg has,List.append_nil,List.map_append]
      exact first
    · simpa [readyToCommit,has] using h1


def CheckedAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) : Option Pending → Prop
  | none => AtError l a s
  | some q => LoopAt l a s 928 a.b.stop [] q

theorem checkedAtEnd (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 66 a.b.stop [] q)
    {server retry : Bool} (role : (peerContext a).server = server) (flag : (peerContext a).retried = retry) :
    ∃ t, Route engine .linuxRV a.b c ((requiredLog a.b q.seen server retry).map Observation.step) s t ∧
      CheckedAt l a t (checked (peerContext a) (some q)) := by
  obtain ⟨u,path,done⟩ := required e c h role flag
  subst server retry
  refine ⟨u,path,?_⟩
  change LoopAt l a u (if complete (peerContext a) q then 928 else 1054) _ _ _ at done
  change CheckedAt l a u (if complete (peerContext a) q then some q else none)
  split at done <;> simp only [*,if_true,if_false]
  · exact done
  · exact ⟨_,_,_,done⟩

variable {q' : Pending} {y : Wire} {d : Invocation} {k : Load .linuxRV}

theorem parseLoop (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (cp : CopyGrant a) (cp' : CopyGrant d) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (pub : PublicWire (peerContext a) (peerContext d) wire y)
    (start : erase q = erase q')
    (left : LoopAt l a s 66 cur wire q) (right : LoopAt k d t 66 cur y q') :
    ∃ log : List (Observation Trace), ∃ u u',
      Route engine .linuxRV a.b (readerChildren a) log s u ∧
      Route engine .linuxRV d.b (readerChildren d) log t u' ∧
      CheckedAt l a u (parse (peerContext a) (wire.length / 2) q wire) ∧
      CheckedAt k d u' (parse (peerContext d) (y.length / 2) q' y) ∧
      cost charge log ≤ 240 * wire.length + 304 := by
  obtain ⟨result,scan⟩ := Scan.total (peerContext a) q wire
  obtain ⟨log,u,u',out,p,r,step,other,next,same,limit⟩ :=
    scanLoop e f z w g g' cp cp' layout ctx scan pub start left right
  rw [scan.reference,next.reference]
  have bound : cost charge log ≤ 240 * wire.length + 288 := limit
  cases result <;> cases out <;> simp only [Option.map_some,Option.map_none,Option.some.injEq,reduceCtorEq] at same
  · exact ⟨log,u,u',p,r,step,other,by omega⟩
  · rename_i x x'
    have seen : x.seen = x'.seen := by have eq := congrArg Pending.seen same;exact eq
    obtain ⟨v,p₁,end₁⟩ := checkedAtEnd (q := x) e (readerChildren a) step ctx.server ctx.retried
    obtain ⟨v',p₂,end₂⟩ := checkedAtEnd (q := x') f (readerChildren d) other rfl rfl
    have logs : requiredLog a.b x.seen (peerContext d).server (peerContext d).retried =
        requiredLog d.b x'.seen (peerContext d).server (peerContext d).retried := by rw [layout,seen]
    rw [logs] at p₁
    refine ⟨_,_,_,p.append p₁,r.append p₂,end₁,end₂,?_⟩
    erw [costAppend,costSteps]
    have := requiredBound d.b x'.seen (peerContext d).server (peerContext d).retried
    omega

end Quic.TPRead.RISCV64
