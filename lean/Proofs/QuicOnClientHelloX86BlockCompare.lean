import Proofs.QuicOnClientHelloX86BlockSites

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

def blockCompareLog (b : Buffers) : List Event :=
  [⟨b.entry+805,3,[]⟩,
   ⟨b.entry+808,3,[]⟩,
   ⟨b.entry+811,3,[]⟩,
   ⟨b.entry+814,6,[]⟩]

theorem blockCompareScope (e : Loaded l a) : Scoped os.profile a.b (blockCompareLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 805)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 808)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 811)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 814)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem compareLength (e : Loaded l a) (c : Children Cpu) {n : Nat} {cur mask : Address} {xs : Wire}
    (h : PrefixAt a s cur mask xs 805) (value : s.regs.rdx = BitVec.ofNat 64 n)
    (bound : n < 65536) :
    ∃ t, Route engine os.profile a.b c ((blockCompareLog a.b).map Observation.step) s t ∧
      PrefixAt a t cur mask xs (if n = xs.length then 820 else 2464) := by
  have eq := h.tail.matches bound
  have p0 := h.exit.pc
  have r0 := at_inst805 (s := s) e h.exit.frame h.exit.live p0
  let u1 := inst805 s
  have p1 : u1.rip = a.b.entry + 808 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst808 (s := u1) e h.exit.frame h.exit.live p1
  let u2 := inst808 u1
  have p2 : u2.rip = a.b.entry + 811 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst811 (s := u2) e h.exit.frame h.exit.live p2
  let u3 := inst811 u2
  have p3 : u3.rip = a.b.entry + 814 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst814 (s := u3) e h.exit.frame h.exit.live p3
  have path : Path engine os.profile a.b (blockCompareLog a.b) s (inst814 u3) := by
    simpa [observe,blockCompareLog,p0,p1,p2,p3] using r0.append (r1.append (r2.append (r3)))
  have flag : Cc.ne.eval u3.flags = decide (n ≠ xs.length) := by
    change Cc.ne.eval (Flags.sub .q (s.regs.r13-s.regs.rax) s.regs.rdx u2.flags) = _
    rw [different,h.limit,h.next,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (blockCompareScope e)
  rw [inst814,flag] at run
  by_cases same : n = xs.length
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ xs.length from fun bad => bad same)] at run ⊢
    have target : u3.rip + 6 = a.b.entry + 820 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u3.rip + 6 + 1644 = a.b.entry + 2464 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩

end Quic.OnClientHello.X86_64
