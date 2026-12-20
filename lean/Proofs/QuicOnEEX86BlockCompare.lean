import Proofs.QuicOnEEX86BlockHeader

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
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

theorem different (a b : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega

def compareLog (b : Buffers) : List Event :=
  [⟨b.entry+127,3,[]⟩,
   ⟨b.entry+130,3,[]⟩,
   ⟨b.entry+133,3,[]⟩,
   ⟨b.entry+136,6,[]⟩]

theorem compareScope (e : Loaded l a) : Scoped os.profile a.b (compareLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 127)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 130)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 133)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 136)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem compareLength (e : Loaded l a) (c : Children Cpu) {n : Nat} {xs : Wire}
    (h : BlockAt a s xs 127) (value : s.regs.rdx = BitVec.ofNat 64 n)
    (bound : n < 65536) :
    ∃ t, Route engine os.profile a.b c ((compareLog a.b).map Observation.step) s t ∧
      BlockAt a t xs (if n = xs.length then 142 else 548) := by
  have eq := h.tail.matches bound
  have p0 := h.exit.pc
  have r0 := at_inst127 (s := s) e h.exit.frame h.exit.live p0
  let u1 := inst127 s
  have p1 : u1.rip = a.b.entry + 130 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst130 (s := u1) e h.exit.frame h.exit.live p1
  let u2 := inst130 u1
  have p2 : u2.rip = a.b.entry + 133 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst133 (s := u2) e h.exit.frame h.exit.live p2
  let u3 := inst133 u2
  have p3 : u3.rip = a.b.entry + 136 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst136 (s := u3) e h.exit.frame h.exit.live p3
  have path : Path engine os.profile a.b (compareLog a.b) s (inst136 u3) := by
    simpa [observe,compareLog,p0,p1,p2,p3] using r0.append (r1.append (r2.append (r3)))
  have flag : Cc.ne.eval u3.flags = decide (n ≠ xs.length) := by
    change Cc.ne.eval (Flags.sub .q (s.regs.r13-s.regs.rax) s.regs.rdx u2.flags) = _
    rw [different,h.limit,h.next,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (compareScope e)
  rw [inst136,flag] at run
  by_cases same : n = xs.length
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ xs.length from fun bad => bad same)] at run ⊢
    have target : u3.rip + 6 = a.b.entry + 142 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.flags,h.direction,h.next⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u3.rip + 6 + 406 = a.b.entry + 548 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+548) = true :=
      (e.executable _ (e.geometry.site (d := 548) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.flags,h.direction,h.next⟩

end Quic.OnEE.X86_64
