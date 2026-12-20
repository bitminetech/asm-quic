import Proofs.QuicOnClientHelloX86SessionSites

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

def zeroLog (b : Buffers) : List Event :=
  [⟨b.entry+243,3,[]⟩,
   ⟨b.entry+246,6,[]⟩]

theorem zeroScope (e : Loaded l a) : Scoped os.profile a.b (zeroLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 243)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 246)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem checkZero (e : Loaded l a) (c : Children Cpu) {n : Nat} {xs : Wire}
    (h : SessionLengthAt a s xs 243) (value : s.regs.rdx = BitVec.ofNat 64 n)
    (bound : n < 256) :
    ∃ t, Route engine os.profile a.b c ((zeroLog a.b).map Observation.step) s t ∧
      SessionLengthAt a t xs (if n = 0 then 252 else 2499) := by
  have eq : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.exit.pc
  have r0 := at_inst243 (s := s) e h.exit.frame h.exit.live p0
  let u := inst243 s
  have p1 : u.rip = a.b.entry + 246 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst246 (s := u) e h.exit.frame h.exit.live p1
  have path : Path engine os.profile a.b (zeroLog a.b) s (inst246 u) := by
    simpa [observe,zeroLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (n ≠ 0) := by
    change Cc.ne.eval (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags) = _
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask,eq]
  have run := Route.block (c := c) path (zeroScope e)
  rw [inst246,flag] at run
  by_cases same : n = 0
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 0 from fun bad => bad same)] at run ⊢
    have target : u.rip + 6 = a.b.entry + 252 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.rip + 6 + 2247 = a.b.entry + 2499 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2499) = true :=
      (e.executable _ (e.geometry.site (d := 2499) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩

end Quic.OnClientHello.X86_64
