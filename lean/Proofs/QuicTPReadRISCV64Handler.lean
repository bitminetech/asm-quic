import Proofs.QuicTPReadRISCV64Select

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

def handler (key : Nat) : Nat :=
  if key = Selector.original.key then selectDest .original else
  if key = Selector.token.key then selectDest .token else
  if key = Selector.migration.key then selectDest .migration else
  if key = Selector.preferred.key then selectDest .preferred else
  if key = Selector.initial.key then selectDest .initial else
  if key = Selector.retry.key then selectDest .retry else
  312

def dispatchLog (b : Buffers) (key : Nat) : List Event :=
  selectLog .original b ++ if key = Selector.original.key then [] else
  selectLog .token b ++ if key = Selector.token.key then [] else
  selectLog .migration b ++ if key = Selector.migration.key then [] else
  selectLog .preferred b ++ if key = Selector.preferred.key then [] else
  selectLog .initial b ++ if key = Selector.initial.key then [] else
  selectLog .retry b

theorem dispatchLength (b : Buffers) (key : Nat) : (dispatchLog b key).length ≤ 12 := by
  unfold dispatchLog
  repeat' first | split | (simp [selectLog] <;> done)

theorem dispatch (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 278 cur wire q id.val) (args : Payload a s cur id n) :
    ∃ t, Route engine .linuxRV a.b c ((dispatchLog a.b id.val).map Observation.step) s t ∧
      MarkedAt l a t (handler id.val) cur wire q id.val ∧ Payload a t cur id n := by
  unfold dispatchLog handler
  obtain ⟨s0,r0,h0,p0⟩ := selectCase .original e c h args
  by_cases b0 : id.val = Selector.original.key
  · rw [if_pos b0] at h0
    simp only [if_pos b0,List.append_nil]
    exact ⟨_,r0,h0,p0⟩
  rw [if_neg b0] at h0 ⊢
  rw [if_neg b0]
  obtain ⟨s1,r1,h1,p1⟩ := selectCase .token e c h0 p0
  by_cases b1 : id.val = Selector.token.key
  · rw [if_pos b1] at h1
    simp only [if_pos b1,List.append_nil,List.map_append]
    exact ⟨_,(r0.append r1),h1,p1⟩
  rw [if_neg b1] at h1 ⊢
  rw [if_neg b1]
  obtain ⟨s2,r2,h2,p2⟩ := selectCase .migration e c h1 p1
  by_cases b2 : id.val = Selector.migration.key
  · rw [if_pos b2] at h2
    simp only [if_pos b2,List.append_nil,List.map_append,← List.append_assoc]
    exact ⟨_,((r0.append r1).append r2),h2,p2⟩
  rw [if_neg b2] at h2 ⊢
  rw [if_neg b2]
  obtain ⟨s3,r3,h3,p3⟩ := selectCase .preferred e c h2 p2
  by_cases b3 : id.val = Selector.preferred.key
  · rw [if_pos b3] at h3
    simp only [if_pos b3,List.append_nil,List.map_append,← List.append_assoc]
    exact ⟨_,(((r0.append r1).append r2).append r3),h3,p3⟩
  rw [if_neg b3] at h3 ⊢
  rw [if_neg b3]
  obtain ⟨s4,r4,h4,p4⟩ := selectCase .initial e c h3 p3
  by_cases b4 : id.val = Selector.initial.key
  · rw [if_pos b4] at h4
    simp only [if_pos b4,List.append_nil,List.map_append,← List.append_assoc]
    exact ⟨_,((((r0.append r1).append r2).append r3).append r4),h4,p4⟩
  rw [if_neg b4] at h4 ⊢
  rw [if_neg b4]
  obtain ⟨s5,r5,h5,p5⟩ := selectCase .retry e c h4 p4
  simp only [List.map_append,← List.append_assoc]
  exact ⟨_,(((((r0.append r1).append r2).append r3).append r4).append r5),h5,p5⟩

def knownLog (α : Type) (b : Buffers) (cur : Address) (wire : Wire) (key : Nat) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) α)) :=
  fieldLog α b cur wire ++ (duplicateLog b).map Observation.step ++
    (markLog b).map Observation.step ++ (dispatchLog b key).map Observation.step

theorem freshField (e : Loaded l a) (z : DecoderGrant a) (rest : Children RAMMachine)
    (h : LoopAt l a s 66 cur wire q) (ok : field wire = some (key,v,xs))
    (known : key ≤ 16) (fresh : key ∉ q.seen) :
    ∃ t first body id n, Route engine .linuxRV a.b (decodedChildren a rest)
        (knownLog rest.Log a.b cur wire key) s t ∧
      MarkedAt l a t (handler key) first body q key ∧
      Payload a t first id n ∧ id.val = key ∧ n.val = v.length ∧
      v = body.take n.val ∧ xs = body.drop n.val ∧
      Span a.b (bytes a a.initial) cur first (first + BitVec.ofNat 64 n.val) wire v xs key ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge)
        (knownLog rest.Log a.b cur wire key) ≤ 311 := by
  obtain ⟨u,first,body,id,n,path,start,args,keyEq,len,val,tail,span,bound⟩ := completeField e z rest h ok
  subst key
  rw [if_neg (Nat.not_lt.mpr known)] at start
  obtain ⟨t,r1,k,data,bitValue⟩ := checkDuplicate e (decodedChildren a rest) start args known
  rw [if_neg fresh] at k
  obtain ⟨w,r2,mark,info⟩ := markID e (decodedChildren a rest) k data bitValue
  obtain ⟨out,r3,dest,final⟩ := dispatch e (decodedChildren a rest) mark info
  refine ⟨out,first,body,id,n,((path.append r1).append r2).append r3,dest,final,rfl,len,val,tail,span,?_⟩
  intro charge
  rw [knownLog,costAppend,costAppend,costAppend,costSteps,costSteps,costSteps]
  have dup : (duplicateLog a.b).length = 4 := rfl
  have update : (markLog a.b).length = 1 := rfl
  have := dispatchLength a.b id.val
  have := bound charge
  omega

end Quic.TPRead.RISCV64
