import Proofs.QuicOnClientHelloRISCV64Publish

noncomputable section
namespace Quic.OnClientHello.RISCV64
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
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def statusLog (b : Buffers) : List Event :=
  [⟨address b.entry 1396,fetchWidth (address b.entry 1396) 1396,[]⟩]

theorem statusScope (e : Loaded l a) : Scoped .linuxRV a.b (statusLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1396)
    (by change 1396 + _ ≤ 1482;have := (fw 1396).2;omega) (fw 1396).1 noAccess) ?_
  exact .empty

def resumeLog (b : Buffers) (code : Address) : List Event :=
  statusLog b ++ if code = 0 then selectionLog b else []

theorem resumeBound (b : Buffers) (code : Address) :
    (resumeLog b code).length ≤ 7 := by
  unfold resumeLog
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem afterReader {origin : RAMMachine} {choice : Selection} {code : Address} (e : Loaded l a)
    (c : Children RAMMachine) (f : ReaderBack l a s 1396 origin) (h : Carried a s choice)
    (status : HasWord s 10 code) :
    ∃ t, Route engine .linuxRV a.b c ((resumeLog a.b code).map Observation.step) s t ∧
      Ready (origin := origin) l a t ∧ HasWord t 10 code ∧
      bytes a t = (if code = 0 then selectedBytes a.b (bytes a s) choice else bytes a s) := by
  rw [resumeLog]
  have br := one_branch e f.pc (lhs := 10) (rhs := 0) (target := 1450)
    (by decide +kernel) (inst1396 s (e.controls _ f.pc.frame).2.1) .ne 54 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have path := br.1.path
  rw [show [observe (address l.actualEntry 1396) 1396 s] = statusLog a.b by
    rw [← e.located.entry];rfl] at path
  have run := Route.block (c := c) path (statusScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,bne_iff_ne] at br run
  by_cases yes : code = 0
  · simp only [yes,ne_eq,not_true_eq_false,if_true,if_false,List.map_append] at br run status ⊢
    let v := skipStep l.actualEntry 1396 s
    have next : ReaderBack l a v 1398 origin := ⟨br.2,f.sp.skip,f.bank⟩
    obtain ⟨t,stores,done,result,bytesEq⟩ := publishSelection e c next
      (choice := choice) ⟨h.tls.skip,h.key.skip,h.group.skip,h.length.skip⟩ status.skip
    exact ⟨t,run.append stores,done,result,bytesEq⟩
  · simp only [if_neg yes,if_pos yes,List.append_nil] at br run ⊢
    exact ⟨_,run,⟨br.2,f.sp.jump,f.bank⟩,status.jump,rfl⟩

end Quic.OnClientHello.RISCV64
