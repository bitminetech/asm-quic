import Proofs.QuicShellBindARM64Socket

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {q : Query} {j : Nat}

theorem page (x d : Address) (sm : d &&& 4095#64 = d)
    (al : x.toNat % 4096 = 0) : (x+d) &&& 0xfffffffffffff000#64 = x := by
  have low : x &&& 4095#64 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change x.toNat &&& (2^12-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod];exact al
  have hi : x &&& ~~~4095#64 = x := by
    have h := @BitVec.and_or_distrib_left 64 x 4095#64 (~~~4095#64)
    rw [BitVec.or_not_self,BitVec.and_allOnes,low] at h
    simp at h
    exact h.symm
  have sep : x &&& d = 0 := by
    rw [← sm,BitVec.and_comm d,← BitVec.and_assoc,low];simp
  have clear : d &&& ~~~4095#64 = 0 := by
    rw [← sm,BitVec.and_assoc,BitVec.and_not_self];simp
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ sep,BitVec.and_comm,BitVec.and_or_distrib_left,
    BitVec.and_comm _ x,BitVec.and_comm _ d]
  change x &&& ~~~4095#64 ||| d &&& ~~~4095#64 = x
  rw [hi,clear];simp


theorem gateAPI (g : Geometry .bind (profile os) p)
    (fit : j < (image .bind (profile os)).imports.length)
    (live : t.status = .Running) (api : t.pc = p.api j) :
    (engine os p env).pc t ≠ some p.ret ∧
    (engine os p env).step t = some (.native none (.api j)) := by
  have mem : (p.api j,Port.api j) ∈ gates (profile os) p := by
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr fit,rfl⟩)
  obtain ⟨hit,back⟩ := g.gatesBound _ _ mem
  refine ⟨fun eq => back (api.symm.trans (Option.some.inj eq)),?_⟩
  change advance .bind (profile os) p t = _
  simp only [advance,live,api,hit]
  all_goals rfl

structure Arrival (os : OS) (p : Key) (s t : State) (r : Report) (d : Option Word)
    (env : Replies) (j : Nat) (q : Query) : Prop extends Parked os p s t r d q where
  localPC : (engine os p env).pc t ≠ some p.ret
  dispatch : (engine os p env).step t = some (.native none (.api j))
  prepared : Ready os p t (.api j) q

theorem Arrival.invoke (g : Geometry .bind (profile os) p)
    (grants : ShellBind.Allowed (platform (profile os)) w env)
    (plain : Plain q) (h : Arrival os p s t r d env j q) :
    Block (model os) p t env q [.native none (.api j) q]
      (fun u => Resumed os p s u (transfer (profile os) q).resume r d env q) := by
  intro qs ys post tail
  refine Executes.invoke (eng := engine os p env) (ev := none) (port := .api j) (xs := ys)
    h.localPC h.dispatch h.prepared (possible (os := os) plain grants t) ?_
  exact fun u rep => tail u (Reply.plain (env := env) g h.toParked plain rep)


end Quic.ShellUDP.Bind.ARM64.BindProof
