import Proofs.QuicOnClientHelloARM64Publish

namespace Quic.OnClientHello.ARM64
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
open Arm64
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def statusLog (b : Buffers) : List Event :=
  [⟨b.entry+1952,4,[]⟩]

theorem statusScope (e : Loaded l a) : Scoped os.profile a.b (statusLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1952)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def resumeLog (b : Buffers) (code : Address) : List Event :=
  statusLog b ++ if code = 0 then selectionLog b else []

theorem resumeBound (b : Buffers) (code : Address) :
    (resumeLog b code).length ≤ 7 := by
  unfold resumeLog
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem afterReader {choice : Selection} {code : Address} (e : Loaded l a)
    (c : Children Arm64.State) (f : ExitAt a s 1952) (h : Carried a s choice)
    (status : reg s 0 = code) :
    ∃ t, Route engine os.profile a.b c ((resumeLog a.b code).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = code ∧
      bytes t.mem = (if code = 0 then selectedBytes a.b (bytes s.mem) choice else bytes s.mem) := by
  rw [resumeLog]
  have p0 : s.pc = a.b.entry + 1952 := f.pc
  have path : Path engine os.profile a.b (statusLog a.b) s (inst1952 s) :=
    at_inst1952 e f.frame f.live p0
  have run := Route.block (c := c) path (statusScope e)
  rw [inst1952,status] at run
  by_cases yes : code = 0
  · simp only [yes,if_true,List.map_append] at run ⊢
    have target : s.pc+4 = a.b.entry+1956 := by rw [p0,BitVec.add_assoc];rfl
    let v := {s with pc := s.pc+4}
    have next : ExitAt a v 1956 := ⟨f.frame,f.live,target,f.sp,f.ambient,f.bank⟩
    obtain ⟨t,stores,done,result,bytesEq⟩ := publishSelection e c next
      (choice := choice) ⟨h.tls,h.key,h.group,h.length⟩ (status.trans yes)
    exact ⟨t,run.append stores,done,result,bytesEq⟩
  · simp only [if_neg yes,List.append_nil] at run ⊢
    have target : s.pc+72 = a.b.entry+2024 := by rw [p0,BitVec.add_assoc];rfl
    exact ⟨_,run,⟨f.frame,f.live,target,f.sp,f.ambient,f.bank⟩,status,rfl⟩

end Quic.OnClientHello.ARM64
