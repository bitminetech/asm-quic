import Proofs.QuicTPReadX86RoleSites

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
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

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def originalRoleLog (b : Buffers) : List Event :=
  [⟨b.entry+881,5,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+886,6,[]⟩]

theorem originalRoleScope (e : Loaded l a) : Scoped os.profile a.b (originalRoleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 881)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads os.profile a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 886)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem originalRoleCheck (e : Loaded l a) (c : Children Cpu)
    (h : MarkedAt a s 881 cur wire q key)
    (args : Payload a s cur id n) :
    ∃ t, Route engine os.profile a.b c ((originalRoleLog a.b).map Observation.step) s t ∧
      MarkedAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).server = false then 892 else 1441) cur wire q key ∧
      Payload a t cur id n := by
  have p0 := h.pc
  have r0 := roleOpStep0 e h.frame h.live h.pc
  let u := roleOp0 s
  have pc : u.rip = a.b.entry + 886 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := roleOpStep1 (s := u) e (h.frame.sameMem rfl) h.live pc
  have path : Path engine os.profile a.b (originalRoleLog a.b) s (roleOp1 u) := by
    have steps := r0.append r1
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,pc,h.conn,originalRoleLog] using steps
  have run := Route.block (c := c) path (originalRoleScope e)
  have flag : Cc.ne.eval u.flags = decide (¬ ((context (view (bytes a.initial.mem) a.b.connection)).server = false)) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags) = _
    rw [different,h.conn]
    rw [read_word _ _ (show (a.b.connection+16).toNat+8 ≤ 2^64 from e.geometry.connectionFit (d := 16) (by decide)),h.mem.roleWord e.geometry e.valid]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,roleZero]
  unfold roleOp1 at run
  rw [flag] at run
  by_cases ok : (context (view (bytes a.initial.mem) a.b.connection)).server = false
  · have good : ¬ ¬ ((context (view (bytes a.initial.mem) a.b.connection)).server = false) := fun bad => bad ok
    simp only [decide_eq_true_eq,if_neg good,if_pos ok] at run ⊢
    have target : u.rip + 6 = a.b.entry + 892 := by
      rw [pc,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,⟨args.key,args.stored,args.len,args.finish⟩⟩
  · simp only [decide_eq_true_eq,if_pos ok,if_neg ok] at run ⊢
    have target : u.rip + 6 + 549 = a.b.entry + 1441 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,⟨args.key,args.stored,args.len,args.finish⟩⟩


def tokenRoleLog (b : Buffers) : List Event :=
  [⟨b.entry+965,5,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+970,6,[]⟩]

theorem tokenRoleScope (e : Loaded l a) : Scoped os.profile a.b (tokenRoleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 965)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads os.profile a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 970)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tokenRoleCheck (e : Loaded l a) (c : Children Cpu)
    (h : MarkedAt a s 965 cur wire q key)
    (args : Payload a s cur id n) :
    ∃ t, Route engine os.profile a.b c ((tokenRoleLog a.b).map Observation.step) s t ∧
      MarkedAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).server = false then 976 else 1441) cur wire q key ∧
      Payload a t cur id n := by
  have p0 := h.pc
  have r0 := roleOpStep2 e h.frame h.live h.pc
  let u := roleOp2 s
  have pc : u.rip = a.b.entry + 970 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := roleOpStep3 (s := u) e (h.frame.sameMem rfl) h.live pc
  have path : Path engine os.profile a.b (tokenRoleLog a.b) s (roleOp3 u) := by
    have steps := r0.append r1
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,pc,h.conn,tokenRoleLog] using steps
  have run := Route.block (c := c) path (tokenRoleScope e)
  have flag : Cc.ne.eval u.flags = decide (¬ ((context (view (bytes a.initial.mem) a.b.connection)).server = false)) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags) = _
    rw [different,h.conn]
    rw [read_word _ _ (show (a.b.connection+16).toNat+8 ≤ 2^64 from e.geometry.connectionFit (d := 16) (by decide)),h.mem.roleWord e.geometry e.valid]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,roleZero]
  unfold roleOp3 at run
  rw [flag] at run
  by_cases ok : (context (view (bytes a.initial.mem) a.b.connection)).server = false
  · have good : ¬ ¬ ((context (view (bytes a.initial.mem) a.b.connection)).server = false) := fun bad => bad ok
    simp only [decide_eq_true_eq,if_neg good,if_pos ok] at run ⊢
    have target : u.rip + 6 = a.b.entry + 976 := by
      rw [pc,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,⟨args.key,args.stored,args.len,args.finish⟩⟩
  · simp only [decide_eq_true_eq,if_pos ok,if_neg ok] at run ⊢
    have target : u.rip + 6 + 465 = a.b.entry + 1441 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,⟨args.key,args.stored,args.len,args.finish⟩⟩


def retryRoleLog (b : Buffers) : List Event :=
  [⟨b.entry+1167,5,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+1172,6,[]⟩]

theorem retryRoleScope (e : Loaded l a) : Scoped os.profile a.b (retryRoleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1167)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads os.profile a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1172)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retryRoleCheck (e : Loaded l a) (c : Children Cpu)
    (h : MarkedAt a s 1167 cur wire q key)
    (args : Payload a s cur id n) :
    ∃ t, Route engine os.profile a.b c ((retryRoleLog a.b).map Observation.step) s t ∧
      MarkedAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).server = false then 1178 else 1441) cur wire q key ∧
      Payload a t cur id n := by
  have p0 := h.pc
  have r0 := roleOpStep4 e h.frame h.live h.pc
  let u := roleOp4 s
  have pc : u.rip = a.b.entry + 1172 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := roleOpStep5 (s := u) e (h.frame.sameMem rfl) h.live pc
  have path : Path engine os.profile a.b (retryRoleLog a.b) s (roleOp5 u) := by
    have steps := r0.append r1
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,pc,h.conn,retryRoleLog] using steps
  have run := Route.block (c := c) path (retryRoleScope e)
  have flag : Cc.ne.eval u.flags = decide (¬ ((context (view (bytes a.initial.mem) a.b.connection)).server = false)) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags) = _
    rw [different,h.conn]
    rw [read_word _ _ (show (a.b.connection+16).toNat+8 ≤ 2^64 from e.geometry.connectionFit (d := 16) (by decide)),h.mem.roleWord e.geometry e.valid]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,roleZero]
  unfold roleOp5 at run
  rw [flag] at run
  by_cases ok : (context (view (bytes a.initial.mem) a.b.connection)).server = false
  · have good : ¬ ¬ ((context (view (bytes a.initial.mem) a.b.connection)).server = false) := fun bad => bad ok
    simp only [decide_eq_true_eq,if_neg good,if_pos ok] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1178 := by
      rw [pc,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,⟨args.key,args.stored,args.len,args.finish⟩⟩
  · simp only [decide_eq_true_eq,if_pos ok,if_neg ok] at run ⊢
    have target : u.rip + 6 + 263 = a.b.entry + 1441 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1441) = true :=
      (e.executable _ (e.geometry.site (d := 1441) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨h.frame.sameMem rfl,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.stage,h.df,h.ambient,h.mem⟩,⟨args.key,args.stored,args.len,args.finish⟩⟩

end Quic.TPRead.X86_64
