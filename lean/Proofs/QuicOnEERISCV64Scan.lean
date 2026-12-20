import Proofs.QuicOnEERISCV64Visit

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {wire : Wire}

private theorem oneVisit {α β : Type} (f : α → List β) (x : α) :
    [x].flatMap f = f x := by simp

theorem scanRun (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children RAMMachine) (n : Nat) (h : LoopAt l a s 96 cur wire q mark)
    (fuel : wire.length / 4 ≤ n) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (protocolChildren a rest))
      ((walk n q cur wire).flatMap (events a.b rest.Log)) s t ∧
      scanned l a t (finalMark mark (walk n q cur wire)) (scan n q wire) := by
  induction n using Nat.strongRecOn generalizing s cur wire q mark with
  | ind n ih =>
    by_cases live : wire = []
    · subst wire
      obtain ⟨result,path⟩ := scan_empty n q cur
      rw [path,result]
      simp only [oneVisit,finalMark,
        List.foldl_cons,List.foldl_nil]
      exact closeRun e rest h
    cases read : extension wire with
    | none =>
      obtain ⟨result,path⟩ := scan_broken n q cur live read
      rw [path,result]
      simp only [oneVisit]
      exact malformedExtension e z (protocolChildren a rest) h live read
    | some triple =>
      obtain ⟨tag,value,xs⟩ := triple
      have size := extension_size read
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨result,path⟩ := scan_more n q cur read
        obtain ⟨u,run,next⟩ := visitRun e z image rest h read
        rw [path,result]
        cases step : accept q tag value with
        | error code =>
          rw [step] at next
          simp only [oneVisit]
          exact ⟨u,run,next⟩
        | ok state =>
          rw [step] at next
          change LoopAt l a u 96 (endOf (cur+4) value) xs state
            (newMark mark (cur,visit q tag value)) at next
          obtain ⟨t,tail,done⟩ := ih n (by omega) next (by omega)
          rw [List.flatMap_cons]
          exact ⟨t,run.append tail,done⟩

end Quic.OnEE.RISCV64
