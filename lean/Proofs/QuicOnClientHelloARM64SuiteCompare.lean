import Proofs.QuicOnClientHelloARM64SuiteMatchSites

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

open Quic.OnEE (word_read)

variable {cur last mask : Address} {xs ys : Wire}

open Arm64

def cipherLog (b : Buffers) : List Event :=
  [⟨b.entry+400,4,[]⟩,
   ⟨b.entry+404,4,[]⟩,
   ⟨b.entry+408,4,[]⟩]

theorem cipherScope (e : Loaded l a) : Scoped os.profile a.b (cipherLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 400)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 404)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 408)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem compareSuite (e : Loaded l a) (c : Children Arm64.State) {n : Nat}
    (h : SuiteAt a s cur last xs ys mask 400) (value : reg s 1 = BitVec.ofNat 64 n)
    (bound : n < 65536) :
    ∃ t, Route engine os.profile a.b c ((cipherLog a.b).map Observation.step) s t ∧
      SuiteAt a t cur last xs ys mask (if n = 4865 then 412 else 312) := by
  have eq : BitVec.ofNat 64 n = 4865#64 ↔ n = 4865 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have mv := at_inst400 (s := s) e h.exit.frame h.exit.live h.exit.pc
  let i := inst400 s
  have p0 : i.pc = a.b.entry + 404 := by
    change s.pc + 4 = _
    rw [h.exit.pc,BitVec.add_assoc];rfl
  have r0 := at_inst404 (s := i) e h.exit.frame h.exit.live p0
  let u := inst404 i
  have p1 : u.pc = a.b.entry + 408 := by
    change i.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst408 (s := u) e h.exit.frame h.exit.live p1
  have path : Path engine os.profile a.b (cipherLog a.b) s (inst408 u) := by
    exact mv.append (r0.append r1)
  have flag : ConditionHolds .NE u.pstate = decide (n ≠ 4865) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 1) (~~~4865#64) true).2 = _
    rw [cmpNE,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (cipherScope e)
  rw [inst408,flag] at run
  by_cases same : n = 4865
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 4865 from fun bad => bad same)] at run ⊢
    have target : u.pc + 4 = a.b.entry + 412 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.window,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.cursor,h.bound,h.savedEnd⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.pc + (-96) = a.b.entry + 312 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.window,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.cursor,h.bound,h.savedEnd⟩

end Quic.OnClientHello.ARM64
