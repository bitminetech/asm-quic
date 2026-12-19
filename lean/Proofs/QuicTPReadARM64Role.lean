import Proofs.QuicTPReadARM64RoleSites

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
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

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def originalRoleLog (b : Buffers) : List Event :=
  [⟨b.entry+772,4,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+776,4,[]⟩]

theorem originalRoleScope (e : Loaded l a) : Scoped os.profile a.b (originalRoleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 772)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads os.profile a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 776)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem originalRoleCheck (e : Loaded l a) (c : Children Arm64.State)
    (h : MarkedAt a s 772 cur wire q key)
    (args : Payload a s cur id n) :
    ∃ t, Route engine os.profile a.b c ((originalRoleLog a.b).map Observation.step) s t ∧
      MarkedAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).server = false then 780 else 1204) cur wire q key ∧
      Payload a t cur id n := by
  have p0 := h.pc
  have r0 := roleOpStep0 e h.frame h.live h.pc
    (by rw [h.conn];exact Framed.read e h.frame _ _ (.inl (e.geometry.connectionRead (d := 16) (by decide))))
  let u := roleOp0 s
  have pc : u.pc = a.b.entry + 776 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := roleOpStep1 (s := u) e h.frame h.live pc
  have path : Path engine os.profile a.b (originalRoleLog a.b) s (roleOp1 u) := by
    have steps := r0.append r1
    have log : [observe a.b.entry 193 s,observe a.b.entry 194 u] = originalRoleLog a.b := by
      change ([⟨a.b.entry+772,4,[(.read,reg s 19+16,8)]⟩,⟨a.b.entry+776,4,[]⟩] : List Event) = _
      rw [h.conn];rfl
    rw [← log];exact steps
  have run := Route.block (c := c) path (originalRoleScope e)
  have val : reg u 9 = BitVec.ofNat 64 (context (view (bytes a.initial.mem) a.b.connection)).server.toNat := by
    change s.mem.read64 (reg s 19+16) = _
    rw [h.conn,read_word _ _ (show (a.b.connection+16).toNat+8 ≤ 2^64 from e.geometry.connectionFit (d := 16) (by decide)),h.mem.roleWord e.geometry e.valid]
  unfold roleOp1 at run
  simp only [val,roleZero] at run
  by_cases ok : (context (view (bytes a.initial.mem) a.b.connection)).server = false
  · simp only [if_pos ok] at run ⊢
    have target : u.pc + 4 = a.b.entry + 780 := by
      rw [pc,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,⟨args.key,args.len,args.finish⟩⟩
  · simp only [if_neg ok] at run ⊢
    have target : u.pc + 428 = a.b.entry + 1204 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,⟨args.key,args.len,args.finish⟩⟩


def tokenRoleLog (b : Buffers) : List Event :=
  [⟨b.entry+848,4,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+852,4,[]⟩]

theorem tokenRoleScope (e : Loaded l a) : Scoped os.profile a.b (tokenRoleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 848)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads os.profile a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 852)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tokenRoleCheck (e : Loaded l a) (c : Children Arm64.State)
    (h : MarkedAt a s 848 cur wire q key)
    (args : Payload a s cur id n) :
    ∃ t, Route engine os.profile a.b c ((tokenRoleLog a.b).map Observation.step) s t ∧
      MarkedAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).server = false then 856 else 1204) cur wire q key ∧
      Payload a t cur id n := by
  have p0 := h.pc
  have r0 := roleOpStep2 e h.frame h.live h.pc
    (by rw [h.conn];exact Framed.read e h.frame _ _ (.inl (e.geometry.connectionRead (d := 16) (by decide))))
  let u := roleOp2 s
  have pc : u.pc = a.b.entry + 852 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := roleOpStep3 (s := u) e h.frame h.live pc
  have path : Path engine os.profile a.b (tokenRoleLog a.b) s (roleOp3 u) := by
    have steps := r0.append r1
    have log : [observe a.b.entry 212 s,observe a.b.entry 213 u] = tokenRoleLog a.b := by
      change ([⟨a.b.entry+848,4,[(.read,reg s 19+16,8)]⟩,⟨a.b.entry+852,4,[]⟩] : List Event) = _
      rw [h.conn];rfl
    rw [← log];exact steps
  have run := Route.block (c := c) path (tokenRoleScope e)
  have val : reg u 9 = BitVec.ofNat 64 (context (view (bytes a.initial.mem) a.b.connection)).server.toNat := by
    change s.mem.read64 (reg s 19+16) = _
    rw [h.conn,read_word _ _ (show (a.b.connection+16).toNat+8 ≤ 2^64 from e.geometry.connectionFit (d := 16) (by decide)),h.mem.roleWord e.geometry e.valid]
  unfold roleOp3 at run
  simp only [val,roleZero] at run
  by_cases ok : (context (view (bytes a.initial.mem) a.b.connection)).server = false
  · simp only [if_pos ok] at run ⊢
    have target : u.pc + 4 = a.b.entry + 856 := by
      rw [pc,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,⟨args.key,args.len,args.finish⟩⟩
  · simp only [if_neg ok] at run ⊢
    have target : u.pc + 352 = a.b.entry + 1204 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,⟨args.key,args.len,args.finish⟩⟩


def retryRoleLog (b : Buffers) : List Event :=
  [⟨b.entry+968,4,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+972,4,[]⟩]

theorem retryRoleScope (e : Loaded l a) : Scoped os.profile a.b (retryRoleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 968)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads os.profile a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 972)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retryRoleCheck (e : Loaded l a) (c : Children Arm64.State)
    (h : MarkedAt a s 968 cur wire q key)
    (args : Payload a s cur id n) :
    ∃ t, Route engine os.profile a.b c ((retryRoleLog a.b).map Observation.step) s t ∧
      MarkedAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).server = false then 976 else 1204) cur wire q key ∧
      Payload a t cur id n := by
  have p0 := h.pc
  have r0 := roleOpStep4 e h.frame h.live h.pc
    (by rw [h.conn];exact Framed.read e h.frame _ _ (.inl (e.geometry.connectionRead (d := 16) (by decide))))
  let u := roleOp4 s
  have pc : u.pc = a.b.entry + 972 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := roleOpStep5 (s := u) e h.frame h.live pc
  have path : Path engine os.profile a.b (retryRoleLog a.b) s (roleOp5 u) := by
    have steps := r0.append r1
    have log : [observe a.b.entry 242 s,observe a.b.entry 243 u] = retryRoleLog a.b := by
      change ([⟨a.b.entry+968,4,[(.read,reg s 19+16,8)]⟩,⟨a.b.entry+972,4,[]⟩] : List Event) = _
      rw [h.conn];rfl
    rw [← log];exact steps
  have run := Route.block (c := c) path (retryRoleScope e)
  have val : reg u 9 = BitVec.ofNat 64 (context (view (bytes a.initial.mem) a.b.connection)).server.toNat := by
    change s.mem.read64 (reg s 19+16) = _
    rw [h.conn,read_word _ _ (show (a.b.connection+16).toNat+8 ≤ 2^64 from e.geometry.connectionFit (d := 16) (by decide)),h.mem.roleWord e.geometry e.valid]
  unfold roleOp5 at run
  simp only [val,roleZero] at run
  by_cases ok : (context (view (bytes a.initial.mem) a.b.connection)).server = false
  · simp only [if_pos ok] at run ⊢
    have target : u.pc + 4 = a.b.entry + 976 := by
      rw [pc,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,⟨args.key,args.len,args.finish⟩⟩
  · simp only [if_neg ok] at run ⊢
    have target : u.pc + 232 = a.b.entry + 1204 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,⟨args.key,args.len,args.finish⟩⟩

end Quic.TPRead.ARM64
