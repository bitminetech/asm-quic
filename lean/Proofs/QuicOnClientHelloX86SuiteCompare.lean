import Proofs.QuicOnClientHelloX86SuiteMatchSites

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

variable {cur last mask : Address} {xs ys : Wire}

def cipherLog (b : Buffers) : List Event :=
  [⟨b.entry+499,7,[]⟩,
   ⟨b.entry+506,6,[]⟩]

theorem cipherScope (e : Loaded l a) : Scoped os.profile a.b (cipherLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 499)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 506)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem compareSuite (e : Loaded l a) (c : Children Cpu) {n : Nat}
    (h : SuiteAt a s cur last xs ys mask 499) (value : s.regs.rdx = BitVec.ofNat 64 n)
    (bound : n < 65536) :
    ∃ t, Route engine os.profile a.b c ((cipherLog a.b).map Observation.step) s t ∧
      SuiteAt a t cur last xs ys mask (if n = 4865 then 512 else 378) := by
  have eq : BitVec.ofNat 64 n = (4865 : Address) ↔ n = 4865 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.exit.pc
  have r0 := at_inst499 (s := s) e h.exit.frame h.exit.live p0
  let u := inst499 s
  have p1 : u.rip = a.b.entry + 506 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst506 (s := u) e h.exit.frame h.exit.live p1
  have path : Path engine os.profile a.b (cipherLog a.b) s (inst506 u) := by
    simpa [observe,cipherLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (n ≠ 4865) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx 4865 s.flags) = _
    rw [different,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (cipherScope e)
  rw [inst506,flag] at run
  by_cases same : n = 4865
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 4865 from fun bad => bad same)] at run ⊢
    have target : u.rip + 6 = a.b.entry + 512 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.window,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.cursor,h.bound,h.savedEnd⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.rip + 6 + (-134) = a.b.entry + 378 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+378) = true :=
      (e.executable _ (e.geometry.site (d := 378) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.window,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.cursor,h.bound,h.savedEnd⟩

end Quic.OnClientHello.X86_64
