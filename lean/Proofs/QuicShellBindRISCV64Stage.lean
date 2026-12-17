import Proofs.QuicShellBindRISCV64TableOps
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}

open Quic.ShellBind (Report)
variable {rpt : Report}

structure RowReady (c : Layout) (p : Key) (s t : RAMMachine) (w : Input)
    (env : Replies) (fd : Word) (loc : Nat) : Prop extends At c p s t 13 loc where
  ctx : t.regs.get? .x9 = some p.arg
  output : t.regs.get? .x19 = some p.list
  slot : t.regs.get? .x21 = some (plus p.arg (rowBase w))
  data : Named c p w env t
  row : Row p ((model c).reader s) ((model c).reader t) w fd

structure IndexReady (c : Layout) (p : Key) (s t : RAMMachine) (w : Input)
    (env : Replies) (fd : Word) (loc : Nat) : Prop extends At c p s t 13 loc where
  output : t.regs.get? .x19 = some p.list
  data : Named c p w env t
  row : Committed p ((model c).reader s) ((model c).reader t) w env fd

theorem stage_publish_linux (e : Loaded c l p s)
    (input : Inputs .linux ((model c).reader s) p w) (room : w.sockets.length < 4)
    (h : Positioned c p s u 248 rpt (some fd))
    (data : Named c p w env u) :
    ∃ t, Segment (engine c p env) p.ret u
      [cpu .bind .linuxRV p 248 4 (.buffer .read 8 8),cpu .bind .linuxRV p 252 4 .none,cpu .bind .linuxRV p 256 4 .none,cpu .bind .linuxRV p 260 2 .none,cpu .bind .linuxRV p 262 2 .none,cpu .bind .linuxRV p 264 4 (.buffer .write (16+40*w.sockets.length) 8)] t ∧
      RowReady c p s t w env fd 268 := by
  have g := e.geometry
  have count := tableCount e input h.draft.context
  have bounds := rowBounds room
  let v92 := update p u 248 4 .x5 (BitVec.ofNat 64 w.sockets.length)
  obtain ⟨run92,f92⟩ := step248 (env := env) e h.toAt h.ctx _ count
  let v93 := update p v92 252 4 .x6 40
  obtain ⟨run93,f93⟩ := step252 (env := env) e f92
  let v94 := update p v93 256 4 .x21 ((BitVec.ofNat 64 w.sockets.length)*40)
  obtain ⟨run94,f94⟩ := step256 (env := env) e f93 _ _ ((updateOther p v92 252 4 .x6 .x5 40 (by decide) (by decide) (by decide)).trans (updateHit p u 248 4 .x5 (BitVec.ofNat 64 w.sockets.length) (by decide))) (updateHit p v92 252 4 .x6 40 (by decide))
  let v95 := update p v94 260 2 .x21 ((BitVec.ofNat 64 w.sockets.length)*40+p.arg)
  obtain ⟨run95,f95⟩ := step260 (env := env) e f94 _ _ (updateHit p v93 256 4 .x21 ((BitVec.ofNat 64 w.sockets.length)*40) (by decide)) ((updateOther p v93 256 4 .x21 .x9 ((BitVec.ofNat 64 w.sockets.length)*40) (by decide) (by decide) (by decide)).trans ((updateOther p v92 252 4 .x6 .x9 40 (by decide) (by decide) (by decide)).trans ((updateOther p u 248 4 .x5 .x9 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans h.ctx)))
  let v96 := update p v95 262 2 .x21 ((BitVec.ofNat 64 w.sockets.length)*40+p.arg+16)
  obtain ⟨run96,f96⟩ := step262 (env := env) e f95 _ (updateHit p v94 260 2 .x21 ((BitVec.ofNat 64 w.sockets.length)*40+p.arg) (by decide))
  have ctx := ((updateOther p v95 262 2 .x21 .x9 ((BitVec.ofNat 64 w.sockets.length)*40+p.arg+16) (by decide) (by decide) (by decide)).trans ((updateOther p v94 260 2 .x21 .x9 ((BitVec.ofNat 64 w.sockets.length)*40+p.arg) (by decide) (by decide) (by decide)).trans ((updateOther p v93 256 4 .x21 .x9 ((BitVec.ofNat 64 w.sockets.length)*40) (by decide) (by decide) (by decide)).trans ((updateOther p v92 252 4 .x6 .x9 40 (by decide) (by decide) (by decide)).trans ((updateOther p u 248 4 .x5 .x9 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans h.ctx)))))
  have out := ((updateOther p v95 262 2 .x21 .x19 ((BitVec.ofNat 64 w.sockets.length)*40+p.arg+16) (by decide) (by decide) (by decide)).trans ((updateOther p v94 260 2 .x21 .x19 ((BitVec.ofNat 64 w.sockets.length)*40+p.arg) (by decide) (by decide) (by decide)).trans ((updateOther p v93 256 4 .x21 .x19 ((BitVec.ofNat 64 w.sockets.length)*40) (by decide) (by decide) (by decide)).trans ((updateOther p v92 252 4 .x6 .x19 40 (by decide) (by decide) (by decide)).trans ((updateOther p u 248 4 .x5 .x19 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans h.output)))))
  have handle := ((updateOther p v95 262 2 .x21 .x20 ((BitVec.ofNat 64 w.sockets.length)*40+p.arg+16) (by decide) (by decide) (by decide)).trans ((updateOther p v94 260 2 .x21 .x20 ((BitVec.ofNat 64 w.sockets.length)*40+p.arg) (by decide) (by decide) (by decide)).trans ((updateOther p v93 256 4 .x21 .x20 ((BitVec.ofNat 64 w.sockets.length)*40) (by decide) (by decide) (by decide)).trans ((updateOther p v92 252 4 .x6 .x20 40 (by decide) (by decide) (by decide)).trans ((updateOther p u 248 4 .x5 .x20 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans (h.handle fd rfl))))))
  have slot : v96.regs.get? .x21 = some (plus p.arg (rowBase w)) := by
    have small : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
    have eq := (updateHit p v95 262 2 .x21 ((BitVec.ofNat 64 w.sockets.length)*40+p.arg+16) (by decide))
    refine eq.trans (congrArg some ?_)
    exact (indexAddr p.arg (BitVec.ofNat 64 w.sockets.length) (by omega)).trans (by rw [small];rfl)
  have fit : AlignedWord (rowBase w) := ⟨by omega,by unfold rowBase;omega⟩
  obtain ⟨write,after⟩ := step264 (env := env) e f96 fit slot fd handle
  obtain ⟨kept,change,_,value⟩ := tableEffect (t := v96) e data fit.1 264 fd
  refine ⟨_,((((run92.append run93).append run94).append run95).append run96).append write,after,?_,?_,?_,kept,
    rowStart g room h.draft.context change count value⟩
  · exact (putTableOther c p v96 264 (rowBase w) fd .x9 (by decide) (by decide)).trans ctx
  · exact (putTableOther c p v96 264 (rowBase w) fd .x19 (by decide) (by decide)).trans out
  · exact (putTableOther c p v96 264 (rowBase w) fd .x21 (by decide) (by decide)).trans slot

theorem stage_copy_linux (e : Loaded c l p s)
    (h : CopyStart c p s u w env fd 278) :
    ∃ t, Segment (engine c p env) p.ret u
      [cpu .bind .linuxRV p 278 4 (.buffer .read 8 8),cpu .bind .linuxRV p 282 4 (.store 0 8),cpu .bind .linuxRV p 286 2 .none,cpu .bind .linuxRV p 288 4 (.buffer .write 8 8)] t ∧
      IndexReady c p s t w env fd 292 := by
  have g := e.geometry
  have count := h.row.count
  have data := h.data
  let v101 := update p u 278 4 .x5 (BitVec.ofNat 64 w.sockets.length)
  obtain ⟨run101,f101⟩ := step278 (env := env) e h.toAt h.ctx _ count
  let x := (BitVec.ofNat 64 w.sockets.length)
  have ctx := ((updateOther p u 278 4 .x5 .x9 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans h.ctx)
  have out := ((updateOther p u 278 4 .x5 .x19 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans h.output)
  have num := (updateHit p u 278 4 .x5 (BitVec.ofNat 64 w.sockets.length) (by decide))
  let v102 := emit c p v101 282 0 x
  obtain ⟨run102,f102⟩ := step282 (env := env) e f101 out x num
  obtain ⟨d1,c1,index⟩ := indexEffect (t := v101) e data 282 x
  have indexed := h.row.indexed c1 index
  have r5 := (emitOther c p v101 282 0 x .x5 (by decide) (by decide)).trans num
  have r9 := (emitOther c p v101 282 0 x .x9 (by decide) (by decide)).trans ctx
  have r19 := (emitOther c p v101 282 0 x .x19 (by decide) (by decide)).trans out
  let v103 := update p v102 286 2 .x5 (x+1)
  obtain ⟨run103,f103⟩ := step286 (env := env) e f102 x r5
  have addr := (updateOther p v102 286 2 .x5 .x9 (x+1) (by decide) (by decide) (by decide)).trans r9
  have list := (updateOther p v102 286 2 .x5 .x19 (x+1) (by decide) (by decide) (by decide)).trans r19
  have inc := updateHit p v102 286 2 .x5 (x+1) (by decide)
  obtain ⟨run104,f104⟩ := step288 (env := env) e f103 addr (x+1) inc
  obtain ⟨d2,c2,same,value⟩ := tableEffect (t := v103) (n := 8) e d1 (by decide) 288 (x+1)
  refine ⟨_,((run101.append run102).append run103).append run104,f104,?_,d2,
    indexed.commit c2 same ?_⟩
  · exact (putTableOther c p v103 288 8 (x+1) .x19 (by decide) (by decide)).trans list
  · rw [BitVec.ofNat_add]
    exact value


end Quic.ShellUDP.Bind.RISCV64.BindProof
