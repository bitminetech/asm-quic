import Proofs.QuicShellBindX86Socket

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {q : Query} {j : Nat}

open Quic.ShellSockaddr (Within)

theorem withinRegion {v x : Address} {r : Region} (valid : r.Valid)
    (fit : inside r v n) (hit : Within v n x) : r.Contains x := by
  obtain ⟨i,lt,rfl⟩ := hit
  exact offset_in valid fit lt

theorem withinSelf {v x : Address} (valid : v.toNat+n ≤ 2^64)
    (hit : Within v n x) : (Region.mk v n).Contains x :=
  withinRegion valid (show inside ⟨v,n⟩ v n from ⟨Nat.le_refl _,Nat.le_refl _⟩) hit

theorem callSlotNat (g : Geometry .bind (profile os) p) :
    (p.frame .bind (profile os)-8).toNat + 8 = (p.frame .bind (profile os)).toNat := by
  have low := g.low
  have fn := g.frame_nat
  have sz : (profile os).stack = 8 := by cases os <;> rfl
  have eq := sub_fit (p.frame .bind (profile os)) (d := 8) (by omega)
  change (_ - BitVec.ofNat 64 8).toNat + 8 = _
  rw [eq];omega


def returnCell (os : OS) (p : Key) (x : Address) :=
  ShellSockaddr.Within (p.frame .bind (profile os)-8) 8 x

theorem retBelow (g : Geometry .bind (profile os) p) {x : Address} (hx : returnCell os p x) :
    (p.stack .bind (profile os)).Contains x ∧ x.toNat < (p.frame .bind (profile os)).toNat := by
  have slot := g.callSlot (by cases os <;> rfl)
  have ok := withinSelf (Nat.le_trans slot.2 g.stackValid) hx
  refine ⟨withinRegion g.stackValid slot hx,?_⟩
  rw [← callSlotNat g]
  exact ok.2

def preArgs (os : OS) (p : Key) (u : Cpu) (port : Port) (q : Query) :=
  ∀ m, MemoryFrame (returnCell os p) u.mem m →
    Arguments (profile os) p port (args os {u with mem := m,regs := {u.regs with rsp := u.regs.rsp-8}})
      m.read (m.readSize .d) q

theorem gateAPI (g : Geometry .bind (profile os) p)
    (fit : j < (image .bind (profile os)).imports.length)
    (live : t.ms = none) (api : t.rip = p.api j) :
    (engine os p env).pc t ≠ some p.ret ∧
    (engine os p env).step t = some (.native none (.api j)) := by
  have mem : (p.api j,Port.api j) ∈ gates (profile os) p := by
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr fit,rfl⟩)
  obtain ⟨hit,back⟩ := g.gatesBound _ _ mem
  refine ⟨fun eq => back (api.symm.trans (Option.some.inj eq)),?_⟩
  change advance .bind (profile os) p t = _
  simp only [advance,live,api,hit,Option.isNone_none]
  all_goals rfl

structure Arrival (os : OS) (p : Key) (s t : Cpu) (r : Report) (d : Option Word)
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


end Quic.ShellUDP.Bind.X86_64.BindProof
