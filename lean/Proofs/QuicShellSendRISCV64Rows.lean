import Proofs.QuicShellSendRISCV64Branches
import Proofs.QuicShellSendCursor

noncomputable section
namespace Quic.ShellUDP.RISCV64.SendProof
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

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}
set_option linter.unusedSimpArgs false

theorem step50 (e : Loaded c l p s) (f : At c p s t 13 50) (x : Word) (hx : t.regs.get? .x18 = some x) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 50 2 .none]
      (update p t 50 2 .x20 x) ∧
    At c p s (update p t 50 2 .x20 x) 13 52 := by
  refine regStep e f (by decide) (by decide) (decoded50 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 50 2
    have rx := read18 u x ((read_put_other _ .nextPC .x18 _ (by decide)).trans hx)
    have zero : (rX_bits (r 0)).run u = .ok 0 u := rfl
    have wr := write20 u x
    have wr2 : (wX_bits (r 20) (0#64+x)).run u = .ok () (put u .x20 x) := by erw [BitVec.zero_add];exact wr
    exact executeAdd u (r 0) (r 18) (r 20) 0 x zero rx _ wr2
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 50 (by decide)]
    rfl

theorem step62 (e : Loaded c l p s) (f : At c p s t 13 62) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 62 2 .none]
      (update p t 62 2 .x6 1) ∧
    At c p s (update p t 62 2 .x6 1) 13 64 := by
  refine regStep e f (by decide) (by decide) (decoded62 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 62 2
    exact add_immediate 1 (r 0) (r 6) 0 rfl (write6 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 62 (by decide)]
    rfl

theorem step80 (e : Loaded c l p s) (f : At c p s t 13 80) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 80 4 .none]
      (update p t 80 4 .x6 40) ∧
    At c p s (update p t 80 4 .x6 40) 13 84 := by
  refine regStep e f (by decide) (by decide) (decoded80 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 80 4
    exact add_immediate 40 (r 0) (r 6) 0 rfl (write6 u _)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 80 (by decide)]
    rfl

theorem step72 (e : Loaded c l p s) (f : At c p s t 13 72)
    (src : t.regs.get? .x9 = some p.arg) (value : Word)
    (word : mappedBytes c.mapping (p.arg+8) 8 = value) :
    Segment (engine c p) p.ret t [cpu .send .linuxRV p 72 4 (.buffer .read 8 8)]
      (update p t 72 4 .x6 value) ∧
    At c p s (update p t 72 4 .x6 value) 13 76 := by
  refine regStep e f (by decide) (by decide) (decoded72 e f) _ _ (by decide) (by decide)
    (by decide) ?_ ?_
  · let u := stage p t 72 4
    have fu := f.toSaved.nextPC 72 4
    have src' := read9 u _ ((read_put_other _ .nextPC .x9 _ (by decide)).trans src)
    change (execute_LOAD 8 (r 9) (r 6) false 8).run u = _
    refine executeLoad _ _ _ _ _ _ ?_ (write6 u value)
    change (vmem_read (r 9) (8#64) 8 (.Load .Data) false false false).run u = _
    apply grantRead e fu.stable _ src'
    · rw [← word]
      exact e.contextRead u fu.stable 8 (by exact ⟨by decide,by decide⟩)
    · exact alignedOffset _ _ e.geometry.aligned (by decide)
  · simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 72 (by decide)]
    change (do let x ← t.regs.get? .x9
               pure (⟨plus p.entry 72,4,[(.read,x+8,8)]⟩ : Event)) = _
    rw [src]
    rfl

theorem header_linux (e : Loaded c l p s)
    (input : Send.Inputs (platform .linuxRV) ((model c).reader s) p w)
    (off : Nat) (r : Row) (u : RAMMachine) (h : Cursor c p s w off u)
    (fits : off+r.size ≤ Send.stop w) (ok : r.Valid)
    (mem : Send.RowAt ((model c).reader s) (plus p.list off) r) :
    ∃ t, Segment (engine c p) p.ret u (Send.testPlan p .linuxRV ++ Send.headerPlan p off .linuxRV) t ∧
      match r.body with
      | .other _ => Cursor c p s w (off+r.size) t
      | .send _ => Picked c p s w off (off+r.size) 68 t := by
  have room := input.bound
  have lo := ok.1
  have nextAligned : (off+r.size)%8 = 0 := by have := ok.2.1; have := h.aligned;omega
  have ord : (plus p.list off).toNat < (plus p.list (Send.stop w)).toNat :=
    input.before e.geometry (by omega)
  let v := branch p u 46 4 50 false
  obtain ⟨pre,ready⟩ := skip46 e h.toAt _ h.here _ h.limit (by
    simp [zopz0zKzJ_u,Sail.BitVec.toNatInt];omega)
  have size : mappedBytes c.mapping (plus p.list off+0) 8 = BitVec.ofNat 64 r.size := by
    simpa using (show mappedBytes c.mapping (plus p.list off) 8 = BitVec.ofNat 64 r.size from Option.some.inj mem.size)
  let v20 := update p v 50 2 .x20 (plus p.list off)
  obtain ⟨run20,f20⟩ := step50 e ready (plus p.list off) ((branchOther p u 46 4 50 false .x18 (by decide) (by decide)).trans h.here)
  let v21 := update p v20 52 4 .x5 (BitVec.ofNat 64 r.size)
  obtain ⟨run21,f21⟩ := step52 e f20 off (by omega) h.aligned (updateHit p v 50 2 .x20 (plus p.list off) (by decide)) (BitVec.ofNat 64 r.size) size
  let v22 := update p v21 56 2 .x18 ((plus p.list off)+(BitVec.ofNat 64 r.size))
  obtain ⟨run22,f22⟩ := step56 e f21 (plus p.list off) (BitVec.ofNat 64 r.size) ((updateOther p v20 52 4 .x5 .x18 (BitVec.ofNat 64 r.size) (by decide) (by decide) (by decide)).trans ((updateOther p v 50 2 .x20 .x18 (plus p.list off) (by decide) (by decide) (by decide)).trans ((branchOther p u 46 4 50 false .x18 (by decide) (by decide)).trans h.here))) (updateHit p v20 52 4 .x5 (BitVec.ofNat 64 r.size) (by decide))
  let v23 := update p v22 58 4 .x5 r.body.kind
  obtain ⟨run23,f23⟩ := step58 e f22 off (by omega) h.aligned ((updateOther p v21 56 2 .x18 .x20 ((plus p.list off)+(BitVec.ofNat 64 r.size)) (by decide) (by decide) (by decide)).trans ((updateOther p v20 52 4 .x5 .x20 (BitVec.ofNat 64 r.size) (by decide) (by decide) (by decide)).trans (updateHit p v 50 2 .x20 (plus p.list off) (by decide)))) r.body.kind (Option.some.inj mem.kind)
  let v24 := update p v23 62 2 .x6 1
  obtain ⟨run24,f24⟩ := step62 e f23
  have ctx := ((updateOther p v23 62 2 .x6 .x9 1 (by decide) (by decide) (by decide)).trans ((updateOther p v22 58 4 .x5 .x9 r.body.kind (by decide) (by decide) (by decide)).trans ((updateOther p v21 56 2 .x18 .x9 ((plus p.list off)+(BitVec.ofNat 64 r.size)) (by decide) (by decide) (by decide)).trans ((updateOther p v20 52 4 .x5 .x9 (BitVec.ofNat 64 r.size) (by decide) (by decide) (by decide)).trans ((updateOther p v 50 2 .x20 .x9 (plus p.list off) (by decide) (by decide) (by decide)).trans ((branchOther p u 46 4 50 false .x9 (by decide) (by decide)).trans h.ctx))))))
  have lim := ((updateOther p v23 62 2 .x6 .x19 1 (by decide) (by decide) (by decide)).trans ((updateOther p v22 58 4 .x5 .x19 r.body.kind (by decide) (by decide) (by decide)).trans ((updateOther p v21 56 2 .x18 .x19 ((plus p.list off)+(BitVec.ofNat 64 r.size)) (by decide) (by decide) (by decide)).trans ((updateOther p v20 52 4 .x5 .x19 (BitVec.ofNat 64 r.size) (by decide) (by decide) (by decide)).trans ((updateOther p v 50 2 .x20 .x19 (plus p.list off) (by decide) (by decide) (by decide)).trans ((branchOther p u 46 4 50 false .x19 (by decide) (by decide)).trans h.limit))))))
  have row := ((updateOther p v23 62 2 .x6 .x20 1 (by decide) (by decide) (by decide)).trans ((updateOther p v22 58 4 .x5 .x20 r.body.kind (by decide) (by decide) (by decide)).trans ((updateOther p v21 56 2 .x18 .x20 ((plus p.list off)+(BitVec.ofNat 64 r.size)) (by decide) (by decide) (by decide)).trans ((updateOther p v20 52 4 .x5 .x20 (BitVec.ofNat 64 r.size) (by decide) (by decide) (by decide)).trans (updateHit p v 50 2 .x20 (plus p.list off) (by decide))))))
  have adv : v24.regs.get? .x18 = some (plus p.list (off+r.size)) := by
    rw [← Send.plus_add]
    exact ((updateOther p v23 62 2 .x6 .x18 1 (by decide) (by decide) (by decide)).trans ((updateOther p v22 58 4 .x5 .x18 r.body.kind (by decide) (by decide) (by decide)).trans (updateHit p v21 56 2 .x18 ((plus p.list off)+(BitVec.ofNat 64 r.size)) (by decide))))
  have kind := ((updateOther p v23 62 2 .x6 .x5 1 (by decide) (by decide) (by decide)).trans (updateHit p v22 58 4 .x5 r.body.kind (by decide)))
  have one := (updateHit p v23 62 2 .x6 1 (by decide))
  have run := (((((pre.append run20).append run21).append run22).append run23).append run24)
  cases body : r.body with
  | other k =>
    obtain ⟨edge,atNext⟩ := take64 e f24 _ kind _ one (by
      rw [body]
      have neq := ok.2.2
      rw [body] at neq
      exact bne_iff_ne.mpr neq)
    have next : LoopState c p s w (off+r.size) 46 (branch p v24 64 4 46 true) :=
      ⟨atNext,(branchOther p v24 64 4 46 true .x9 (by decide) (by decide)).trans ctx,
       (branchOther p v24 64 4 46 true .x18 (by decide) (by decide)).trans adv,
       (branchOther p v24 64 4 46 true .x19 (by decide) (by decide)).trans lim,nextAligned⟩
    exact ⟨_,run.append edge,next⟩
  | send d =>
    obtain ⟨edge,atNext⟩ := skip64 e f24 _ kind _ one (by
      rw [body]
      rfl)
    have next : LoopState c p s w (off+r.size) 68 (branch p v24 64 4 68 false) :=
      ⟨atNext,(branchOther p v24 64 4 68 false .x9 (by decide) (by decide)).trans ctx,
       (branchOther p v24 64 4 68 false .x18 (by decide) (by decide)).trans adv,
       (branchOther p v24 64 4 68 false .x19 (by decide) (by decide)).trans lim,nextAligned⟩
    exact ⟨_,run.append edge,⟨next,(branchOther p v24 64 4 68 false .x20 (by decide) (by decide)).trans row,h.aligned⟩⟩

theorem socket_linux (e : Loaded c l p s)
    (input : Send.Inputs (platform .linuxRV) ((model c).reader s) p w)
    (off next : Nat) (d : Packet) (u : RAMMachine) (h : Picked c p s w off next 68 u)
    (size : off+64+d.payload.length ≤ next) (fits : next ≤ Send.stop w)
    (mem : Send.PacketAt ((model c).reader s) (plus p.list off) d) :
    ∃ t, Segment (engine c p) p.ret u (Send.socketPlan p off .linuxRV) t ∧
      match w.sockets[d.socket.toNat]? with
      | none => Cursor c p s w next t
      | some fd => Found c p s w off next d.socket fd t := by
  have room := input.bound
  have small := input.valid.1
  have count : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length :=
    Nat.mod_eq_of_lt (by omega)
  let v26 := update p u 68 4 .x5 d.socket
  obtain ⟨run26,f26⟩ := step68 e h.toAt off (by omega) h.startAligned h.row d.socket (Option.some.inj mem.socket)
  let v27 := update p v26 72 4 .x6 (BitVec.ofNat 64 w.sockets.length)
  obtain ⟨run27,f27⟩ := step72 e f26 ((updateOther p u 68 4 .x5 .x9 d.socket (by decide) (by decide) (by decide)).trans h.ctx) (BitVec.ofNat 64 w.sockets.length) (Option.some.inj input.count)
  cases hit : w.sockets[d.socket.toNat]? with
  | none =>
    have ord : w.sockets.length ≤ d.socket.toNat := List.getElem?_eq_none_iff.mp hit
    obtain ⟨edge,atNext⟩ := take76 e f27 _ ((updateOther p v26 72 4 .x6 .x5 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans (updateHit p u 68 4 .x5 d.socket (by decide))) _ (updateHit p v26 72 4 .x6 (BitVec.ofNat 64 w.sockets.length) (by decide)) (by
      simp only [zopz0zKzJ_u,Sail.BitVec.toNatInt,count];simp;omega)
    have ready : LoopState c p s w next 46 (branch p v27 76 4 46 true) :=
      ⟨atNext,(branchOther p v27 76 4 46 true .x9 (by decide) (by decide)).trans ((updateOther p v26 72 4 .x6 .x9 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans ((updateOther p u 68 4 .x5 .x9 d.socket (by decide) (by decide) (by decide)).trans h.ctx)),
       (branchOther p v27 76 4 46 true .x18 (by decide) (by decide)).trans ((updateOther p v26 72 4 .x6 .x18 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans ((updateOther p u 68 4 .x5 .x18 d.socket (by decide) (by decide) (by decide)).trans h.here)),
       (branchOther p v27 76 4 46 true .x19 (by decide) (by decide)).trans ((updateOther p v26 72 4 .x6 .x19 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans ((updateOther p u 68 4 .x5 .x19 d.socket (by decide) (by decide) (by decide)).trans h.limit)),h.aligned⟩
    exact ⟨_,(run26.append run27).append edge,ready⟩
  | some fd =>
    have ord : d.socket.toNat < w.sockets.length := (List.getElem?_eq_some_iff.mp hit).choose
    obtain ⟨edge,atNext⟩ := skip76 e f27 _ ((updateOther p v26 72 4 .x6 .x5 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans (updateHit p u 68 4 .x5 d.socket (by decide))) _ (updateHit p v26 72 4 .x6 (BitVec.ofNat 64 w.sockets.length) (by decide)) (by
      simp only [zopz0zKzJ_u,Sail.BitVec.toNatInt,count];simp;omega)
    have ready : LoopState c p s w next 80 (branch p v27 76 4 80 false) :=
      ⟨atNext,(branchOther p v27 76 4 80 false .x9 (by decide) (by decide)).trans ((updateOther p v26 72 4 .x6 .x9 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans ((updateOther p u 68 4 .x5 .x9 d.socket (by decide) (by decide) (by decide)).trans h.ctx)),
       (branchOther p v27 76 4 80 false .x18 (by decide) (by decide)).trans ((updateOther p v26 72 4 .x6 .x18 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans ((updateOther p u 68 4 .x5 .x18 d.socket (by decide) (by decide) (by decide)).trans h.here)),
       (branchOther p v27 76 4 80 false .x19 (by decide) (by decide)).trans ((updateOther p v26 72 4 .x6 .x19 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans ((updateOther p u 68 4 .x5 .x19 d.socket (by decide) (by decide) (by decide)).trans h.limit)),h.aligned⟩
    exact ⟨_,(run26.append run27).append edge,⟨⟨ready,(branchOther p v27 76 4 80 false .x20 (by decide) (by decide)).trans ((updateOther p v26 72 4 .x6 .x20 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans ((updateOther p u 68 4 .x5 .x20 d.socket (by decide) (by decide) (by decide)).trans h.row)),h.startAligned⟩,(branchOther p v27 76 4 80 false .x5 (by decide) (by decide)).trans ((updateOther p v26 72 4 .x6 .x5 (BitVec.ofNat 64 w.sockets.length) (by decide) (by decide) (by decide)).trans (updateHit p u 68 4 .x5 d.socket (by decide)))⟩⟩

end Quic.ShellUDP.RISCV64.SendProof
