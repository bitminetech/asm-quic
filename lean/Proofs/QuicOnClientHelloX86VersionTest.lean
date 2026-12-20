import Proofs.QuicOnClientHelloX86VersionSites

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

theorem different (a b : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega

def compareLog (b : Buffers) : List Event :=
  [⟨b.entry+135,7,[]⟩,
   ⟨b.entry+142,6,[]⟩]

theorem compareScope (e : Loaded l a) : Scoped os.profile a.b (compareLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 135)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 142)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem compareVersion (e : Loaded l a) (c : Children Cpu) {n : Nat} {xs : Wire}
    (h : LegacyAt a s xs 135) (value : s.regs.rdx = BitVec.ofNat 64 n)
    (bound : n < 65536) :
    ∃ t, Route engine os.profile a.b c ((compareLog a.b).map Observation.step) s t ∧
      LegacyAt a t xs (if n = 771 then 148 else 2471) := by
  have eq : BitVec.ofNat 64 n = (771 : Address) ↔ n = 771 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.exit.pc
  have r0 := at_inst135 (s := s) e h.exit.frame h.exit.live p0
  let u := inst135 s
  have p1 : u.rip = a.b.entry + 142 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst142 (s := u) e h.exit.frame h.exit.live p1
  have path : Path engine os.profile a.b (compareLog a.b) s (inst142 u) := by
    simpa [observe,compareLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (n ≠ 771) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx 771 s.flags) = _
    rw [different,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (compareScope e)
  rw [inst142,flag] at run
  by_cases same : n = 771
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 771 from fun bad => bad same)] at run ⊢
    have target : u.rip + 6 = a.b.entry + 148 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.rip + 6 + 2323 = a.b.entry + 2471 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2471) = true :=
      (e.executable _ (e.geometry.site (d := 2471) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩

end Quic.OnClientHello.X86_64
