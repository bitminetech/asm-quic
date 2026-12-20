import Proofs.QuicOnClientHelloX86PrefixByte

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

variable {cur mask : Address} {xs : Wire}

def oneMethodLog (b : Buffers) : List Event :=
  [⟨b.entry+600,4,[]⟩,
   ⟨b.entry+604,6,[]⟩]

theorem oneMethodScope (e : Loaded l a) : Scoped os.profile a.b (oneMethodLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 600)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 604)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkOneMethod (e : Loaded l a) (c : Children Cpu) {n : Nat}
    (h : PrefixAt a s cur mask xs 600) (value : s.regs.rdx = BitVec.ofNat 64 n)
    (bound : n < 256) :
    ∃ t, Route engine os.profile a.b c ((oneMethodLog a.b).map Observation.step) s t ∧
      PrefixAt a t cur mask xs (if n = 1 then 610 else 2471) := by
  have eq : BitVec.ofNat 64 n = (1 : Address) ↔ n = 1 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.exit.pc
  have r0 := at_inst600 (s := s) e h.exit.frame h.exit.live p0
  let u := inst600 s
  have p1 : u.rip = a.b.entry + 604 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst604 (s := u) e h.exit.frame h.exit.live p1
  have path : Path engine os.profile a.b (oneMethodLog a.b) s (inst604 u) := by
    simpa [observe,oneMethodLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (n ≠ 1) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx 1 s.flags) = _
    rw [different,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (oneMethodScope e)
  rw [inst604,flag] at run
  by_cases same : n = 1
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 1 from fun bad => bad same)] at run ⊢
    have target : u.rip + 6 = a.b.entry + 610 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.rip + 6 + 1861 = a.b.entry + 2471 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2471) = true :=
      (e.executable _ (e.geometry.site (d := 2471) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩

def nullMethodLog (b : Buffers) : List Event :=
  [⟨b.entry+688,3,[]⟩,
   ⟨b.entry+691,6,[]⟩]

theorem nullMethodScope (e : Loaded l a) : Scoped os.profile a.b (nullMethodLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 688)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 691)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkNullMethod (e : Loaded l a) (c : Children Cpu) {n : Nat}
    (h : PrefixAt a s cur mask xs 688) (value : s.regs.rdx = BitVec.ofNat 64 n)
    (bound : n < 256) :
    ∃ t, Route engine os.profile a.b c ((nullMethodLog a.b).map Observation.step) s t ∧
      PrefixAt a t cur mask xs (if n = 0 then 697 else 2471) := by
  have eq : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.exit.pc
  have r0 := at_inst688 (s := s) e h.exit.frame h.exit.live p0
  let u := inst688 s
  have p1 : u.rip = a.b.entry + 691 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst691 (s := u) e h.exit.frame h.exit.live p1
  have path : Path engine os.profile a.b (nullMethodLog a.b) s (inst691 u) := by
    simpa [observe,nullMethodLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (n ≠ 0) := by
    change Cc.ne.eval (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags) = _
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask,eq]
  have run := Route.block (c := c) path (nullMethodScope e)
  rw [inst691,flag] at run
  by_cases same : n = 0
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 0 from fun bad => bad same)] at run ⊢
    have target : u.rip + 6 = a.b.entry + 697 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.rip + 6 + 1774 = a.b.entry + 2471 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2471) = true :=
      (e.executable _ (e.geometry.site (d := 2471) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩

end Quic.OnClientHello.X86_64
