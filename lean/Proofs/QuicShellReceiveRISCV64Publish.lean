import Proofs.QuicShellReceiveRISCV64Stores
import Proofs.QuicShellReceiveHeader

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64.ReceiveProof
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

variable {env : ShellReceive.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellReceive (Input Datagram)
open Quic.ShellSockaddr.RISCV64 (read)
variable {w : Input} {past : Prefix} {off i : Nat} {fd : Word}
set_option linter.unusedSimpArgs false

open Quic.ShellSockaddr (nativeLength nativeFamily)
variable {d : Datagram}

structure PreparedCall (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (d : Datagram) (t : RAMMachine) : Prop extends At c p s t 13 168 where
  ctx : t.regs.get? .x9 = some p.arg
  list : t.regs.get? .x18 = some p.list
  index : t.regs.get? .x19 = some (BitVec.ofNat 64 i)
  handle : t.regs.get? .x20 = some fd
  hit : w.sockets[i]? = some fd
  input : t.regs.get? .x10 = some (buffers .linuxRV p off).input
  output : t.regs.get? .x11 = some (buffers .linuxRV p off).output
  header : (mappedBytes (c.snapshot t) (buffers .linuxRV p off).input 2).zeroExtend 64 =
    BitVec.ofNat 64 (nativeFamily .linux d.family)
  source : ∀ j, 2 ≤ j → j < nativeLength d.family →
    read t (c.physical (plus (buffers .linuxRV p off).input j)) = d.source j
  pending : ∃ old, Pending p w past i off d ((model c).reader s) old ((model c).reader t)

theorem publish_linux (e : Loaded c l p s)
    (h : Payload c p s w past i off fd d 126 u) :
    ∃ t, Segment (engine c p env) p.ret u (publishPlan p off .linuxRV) t ∧
      PreparedCall c p s w past i off fd d t := by
  obtain ⟨v,result,res⟩ := h.result
  change v = BitVec.ofNat 64 d.payload.length ∧ Delivered .linuxRV p off d
    (fun x => read u (c.physical x)) (fun x => (mappedBytes (c.snapshot u) x 2).zeroExtend 64) at res
  have count := result.trans (congrArg some res.1)
  have room := h.room
  have al := h.log.align
  have lo := h.log.minimum
  let len := BitVec.ofNat 64 d.payload.length
  let size := BitVec.ofNat 64 d.size
  let used := BitVec.ofNat 64 (off-w.offset)
  let v46 := emit c p u 126 (off+56) len
  obtain ⟨run46,f46⟩ := step126 (env := env) e h.toAt off (by omega) (by omega) h.ptr len count
  have r10_46 := (emitOther c p u 126 (off+56) len .x10 (by decide) (by decide)).trans count
  have r18_46 := (emitOther c p u 126 (off+56) len .x18 (by decide) (by decide)).trans h.list
  have r19_46 := (emitOther c p u 126 (off+56) len .x19 (by decide) (by decide)).trans h.index
  have r20_46 := (emitOther c p u 126 (off+56) len .x20 (by decide) (by decide)).trans h.handle
  have r21_46 := (emitOther c p u 126 (off+56) len .x21 (by decide) (by decide)).trans h.ptr
  have r9_46 := (emitOther c p u 126 (off+56) len .x9 (by decide) (by decide)).trans h.ctx
  have r2_46 := (emitOther c p u 126 (off+56) len .x2 (by decide) (by decide)).trans h.sp
  have put46 := emitPut e u 126 (off+56) len (by omega)
  let v47 := update p v46 130 4 .x5 (len+71)
  obtain ⟨run47,f47⟩ := step130 (env := env) e f46 len r10_46
  have r10_47 := (updateOther p v46 130 4 .x5 .x10 (len+71) (by decide) (by decide) (by decide)).trans r10_46
  have r18_47 := (updateOther p v46 130 4 .x5 .x18 (len+71) (by decide) (by decide) (by decide)).trans r18_46
  have r19_47 := (updateOther p v46 130 4 .x5 .x19 (len+71) (by decide) (by decide) (by decide)).trans r19_46
  have r20_47 := (updateOther p v46 130 4 .x5 .x20 (len+71) (by decide) (by decide) (by decide)).trans r20_46
  have r21_47 := (updateOther p v46 130 4 .x5 .x21 (len+71) (by decide) (by decide) (by decide)).trans r21_46
  have r9_47 := (updateOther p v46 130 4 .x5 .x9 (len+71) (by decide) (by decide) (by decide)).trans r9_46
  have r2_47 := (updateOther p v46 130 4 .x5 .x2 (len+71) (by decide) (by decide) (by decide)).trans r2_46
  have r5_47 := updateHit p v46 130 4 .x5 (len+71) (by decide)
  let v48 := update p v47 134 4 .x5 ((len+71) &&& (-8#64))
  obtain ⟨run48,f48⟩ := step134 (env := env) e f47 (len+71) r5_47
  have r18_48 := (updateOther p v47 134 4 .x5 .x18 ((len+71) &&& (-8#64)) (by decide) (by decide) (by decide)).trans r18_47
  have r19_48 := (updateOther p v47 134 4 .x5 .x19 ((len+71) &&& (-8#64)) (by decide) (by decide) (by decide)).trans r19_47
  have r20_48 := (updateOther p v47 134 4 .x5 .x20 ((len+71) &&& (-8#64)) (by decide) (by decide) (by decide)).trans r20_47
  have r21_48 := (updateOther p v47 134 4 .x5 .x21 ((len+71) &&& (-8#64)) (by decide) (by decide) (by decide)).trans r21_47
  have r9_48 := (updateOther p v47 134 4 .x5 .x9 ((len+71) &&& (-8#64)) (by decide) (by decide) (by decide)).trans r9_47
  have r2_48 := (updateOther p v47 134 4 .x5 .x2 ((len+71) &&& (-8#64)) (by decide) (by decide) (by decide)).trans r2_47
  have r5_48 := updateHit p v47 134 4 .x5 ((len+71) &&& (-8#64)) (by decide)
  have total : v48.regs.get? .x5 = some size := r5_48.trans (congrArg some (rounded d))
  let v49 := emit c p v48 138 off size
  obtain ⟨run49,f49⟩ := step138 (env := env) e f48 off (by omega) (by omega) r21_48 size total
  have r18_49 := (emitOther c p v48 138 off size .x18 (by decide) (by decide)).trans r18_48
  have r19_49 := (emitOther c p v48 138 off size .x19 (by decide) (by decide)).trans r19_48
  have r20_49 := (emitOther c p v48 138 off size .x20 (by decide) (by decide)).trans r20_48
  have r21_49 := (emitOther c p v48 138 off size .x21 (by decide) (by decide)).trans r21_48
  have r9_49 := (emitOther c p v48 138 off size .x9 (by decide) (by decide)).trans r9_48
  have r2_49 := (emitOther c p v48 138 off size .x2 (by decide) (by decide)).trans r2_48
  have r5_49 := (emitOther c p v48 138 off size .x5 (by decide) (by decide)).trans total
  have put49 := emitPut e v48 138 off size (by omega)
  let v50 := update p v49 142 2 .x6 1
  obtain ⟨run50,f50⟩ := step142 (env := env) e f49
  have r18_50 := (updateOther p v49 142 2 .x6 .x18 1 (by decide) (by decide) (by decide)).trans r18_49
  have r19_50 := (updateOther p v49 142 2 .x6 .x19 1 (by decide) (by decide) (by decide)).trans r19_49
  have r20_50 := (updateOther p v49 142 2 .x6 .x20 1 (by decide) (by decide) (by decide)).trans r20_49
  have r21_50 := (updateOther p v49 142 2 .x6 .x21 1 (by decide) (by decide) (by decide)).trans r21_49
  have r9_50 := (updateOther p v49 142 2 .x6 .x9 1 (by decide) (by decide) (by decide)).trans r9_49
  have r2_50 := (updateOther p v49 142 2 .x6 .x2 1 (by decide) (by decide) (by decide)).trans r2_49
  have r5_50 := (updateOther p v49 142 2 .x6 .x5 1 (by decide) (by decide) (by decide)).trans r5_49
  have r6_50 := updateHit p v49 142 2 .x6 1 (by decide)
  let v51 := emit c p v50 144 (off+8) 1
  obtain ⟨run51,f51⟩ := step144 (env := env) e f50 off (by omega) (by omega) r21_50 1 r6_50
  have r18_51 := (emitOther c p v50 144 (off+8) 1 .x18 (by decide) (by decide)).trans r18_50
  have r19_51 := (emitOther c p v50 144 (off+8) 1 .x19 (by decide) (by decide)).trans r19_50
  have r20_51 := (emitOther c p v50 144 (off+8) 1 .x20 (by decide) (by decide)).trans r20_50
  have r21_51 := (emitOther c p v50 144 (off+8) 1 .x21 (by decide) (by decide)).trans r21_50
  have r9_51 := (emitOther c p v50 144 (off+8) 1 .x9 (by decide) (by decide)).trans r9_50
  have r2_51 := (emitOther c p v50 144 (off+8) 1 .x2 (by decide) (by decide)).trans r2_50
  have r5_51 := (emitOther c p v50 144 (off+8) 1 .x5 (by decide) (by decide)).trans r5_50
  have r6_51 := (emitOther c p v50 144 (off+8) 1 .x6 (by decide) (by decide)).trans r6_50
  have put51 := emitPut e v50 144 (off+8) 1 (by omega)
  let v52 := emit c p v51 148 (off+16) (BitVec.ofNat 64 i)
  obtain ⟨run52,f52⟩ := step148 (env := env) e f51 off (by omega) (by omega) r21_51 (BitVec.ofNat 64 i) r19_51
  have r18_52 := (emitOther c p v51 148 (off+16) (BitVec.ofNat 64 i) .x18 (by decide) (by decide)).trans r18_51
  have r19_52 := (emitOther c p v51 148 (off+16) (BitVec.ofNat 64 i) .x19 (by decide) (by decide)).trans r19_51
  have r20_52 := (emitOther c p v51 148 (off+16) (BitVec.ofNat 64 i) .x20 (by decide) (by decide)).trans r20_51
  have r21_52 := (emitOther c p v51 148 (off+16) (BitVec.ofNat 64 i) .x21 (by decide) (by decide)).trans r21_51
  have r9_52 := (emitOther c p v51 148 (off+16) (BitVec.ofNat 64 i) .x9 (by decide) (by decide)).trans r9_51
  have r2_52 := (emitOther c p v51 148 (off+16) (BitVec.ofNat 64 i) .x2 (by decide) (by decide)).trans r2_51
  have r5_52 := (emitOther c p v51 148 (off+16) (BitVec.ofNat 64 i) .x5 (by decide) (by decide)).trans r5_51
  have r6_52 := (emitOther c p v51 148 (off+16) (BitVec.ofNat 64 i) .x6 (by decide) (by decide)).trans r6_51
  have put52 := emitPut e v51 148 (off+16) (BitVec.ofNat 64 i) (by omega)
  have fields : Fields p i off d ((model c).reader u) ((model c).reader v46) ((model c).reader v49) ((model c).reader v51) ((model c).reader v52) :=
    ⟨put46,put49,put51,put52⟩
  let v53 := update p v52 152 4 .x6 used
  obtain ⟨run53,f53⟩ := step152 (env := env) e f52 (by omega) r18_52 used (Option.some.inj (fields.used h.log))
  have r18_53 := (updateOther p v52 152 4 .x6 .x18 used (by decide) (by decide) (by decide)).trans r18_52
  have r19_53 := (updateOther p v52 152 4 .x6 .x19 used (by decide) (by decide) (by decide)).trans r19_52
  have r20_53 := (updateOther p v52 152 4 .x6 .x20 used (by decide) (by decide) (by decide)).trans r20_52
  have r21_53 := (updateOther p v52 152 4 .x6 .x21 used (by decide) (by decide) (by decide)).trans r21_52
  have r9_53 := (updateOther p v52 152 4 .x6 .x9 used (by decide) (by decide) (by decide)).trans r9_52
  have r2_53 := (updateOther p v52 152 4 .x6 .x2 used (by decide) (by decide) (by decide)).trans r2_52
  have r5_53 := (updateOther p v52 152 4 .x6 .x5 used (by decide) (by decide) (by decide)).trans r5_52
  have r6_53 := updateHit p v52 152 4 .x6 used (by decide)
  let v54 := update p v53 156 2 .x6 (used+size)
  obtain ⟨run54,f54⟩ := step156 (env := env) e f53 used size r6_53 r5_53
  have r18_54 := (updateOther p v53 156 2 .x6 .x18 (used+size) (by decide) (by decide) (by decide)).trans r18_53
  have r19_54 := (updateOther p v53 156 2 .x6 .x19 (used+size) (by decide) (by decide) (by decide)).trans r19_53
  have r20_54 := (updateOther p v53 156 2 .x6 .x20 (used+size) (by decide) (by decide) (by decide)).trans r20_53
  have r21_54 := (updateOther p v53 156 2 .x6 .x21 (used+size) (by decide) (by decide) (by decide)).trans r21_53
  have r9_54 := (updateOther p v53 156 2 .x6 .x9 (used+size) (by decide) (by decide) (by decide)).trans r9_53
  have r2_54 := (updateOther p v53 156 2 .x6 .x2 (used+size) (by decide) (by decide) (by decide)).trans r2_53
  have r6_54 := updateHit p v53 156 2 .x6 (used+size) (by decide)
  let v55 := emit c p v54 158 16 (used+size)
  obtain ⟨run55,f55⟩ := step158 (env := env) e f54 (by omega) (by omega) r18_54 (used+size) r6_54
  have r18_55 := (emitOther c p v54 158 16 (used+size) .x18 (by decide) (by decide)).trans r18_54
  have r19_55 := (emitOther c p v54 158 16 (used+size) .x19 (by decide) (by decide)).trans r19_54
  have r20_55 := (emitOther c p v54 158 16 (used+size) .x20 (by decide) (by decide)).trans r20_54
  have r21_55 := (emitOther c p v54 158 16 (used+size) .x21 (by decide) (by decide)).trans r21_54
  have r9_55 := (emitOther c p v54 158 16 (used+size) .x9 (by decide) (by decide)).trans r9_54
  have r2_55 := (emitOther c p v54 158 16 (used+size) .x2 (by decide) (by decide)).trans r2_54
  have put55 := emitPut e v54 158 16 (used+size) (by omega)
  let v56 := update p v55 162 4 .x11 (plus p.list off+24)
  obtain ⟨run56,f56⟩ := step162 (env := env) e f55 (plus p.list off) r21_55
  have r18_56 := (updateOther p v55 162 4 .x11 .x18 (plus p.list off+24) (by decide) (by decide) (by decide)).trans r18_55
  have r19_56 := (updateOther p v55 162 4 .x11 .x19 (plus p.list off+24) (by decide) (by decide) (by decide)).trans r19_55
  have r20_56 := (updateOther p v55 162 4 .x11 .x20 (plus p.list off+24) (by decide) (by decide) (by decide)).trans r20_55
  have r9_56 := (updateOther p v55 162 4 .x11 .x9 (plus p.list off+24) (by decide) (by decide) (by decide)).trans r9_55
  have r2_56 := (updateOther p v55 162 4 .x11 .x2 (plus p.list off+24) (by decide) (by decide) (by decide)).trans r2_55
  have r11_56 := updateHit p v55 162 4 .x11 (plus p.list off+24) (by decide)
  let v57 := update p v56 166 2 .x10 (p.frame .receive .linuxRV+112)
  obtain ⟨run57,f57⟩ := step166 (env := env) e f56 _ r2_56
  have r18_57 := (updateOther p v56 166 2 .x10 .x18 (p.frame .receive .linuxRV+112) (by decide) (by decide) (by decide)).trans r18_56
  have r19_57 := (updateOther p v56 166 2 .x10 .x19 (p.frame .receive .linuxRV+112) (by decide) (by decide) (by decide)).trans r19_56
  have r20_57 := (updateOther p v56 166 2 .x10 .x20 (p.frame .receive .linuxRV+112) (by decide) (by decide) (by decide)).trans r20_56
  have r9_57 := (updateOther p v56 166 2 .x10 .x9 (p.frame .receive .linuxRV+112) (by decide) (by decide) (by decide)).trans r9_56
  have r2_57 := (updateOther p v56 166 2 .x10 .x2 (p.frame .receive .linuxRV+112) (by decide) (by decide) (by decide)).trans r2_56
  have r11_57 := (updateOther p v56 166 2 .x10 .x11 (p.frame .receive .linuxRV+112) (by decide) (by decide) (by decide)).trans r11_56
  have r10_57 := updateHit p v56 166 2 .x10 (p.frame .receive .linuxRV+112) (by decide)
  have same (x : Word) (hx : c.frame.Contains x) : read v57 x = read u x :=
    (emitStack e v54 158 16 (used+size) (by omega) x hx).trans ((emitStack e v51 148 (off+16) (BitVec.ofNat 64 i) (by omega) x hx).trans ((emitStack e v50 144 (off+8) 1 (by omega) x hx).trans ((emitStack e v48 138 off size (by omega) x hx).trans ((emitStack e u 126 (off+56) len (by omega) x hx)))))
  let src := (buffers .linuxRV p off).input
  have data (j : Nat) (hj : j < 32) :
      read v57 (c.physical (plus src j)) = read u (c.physical (plus src j)) := by
    apply same
    change c.frame.Contains (c.physical (plus (p.frame .receive .linuxRV) 112 + BitVec.ofNat 64 j))
    rw [plus_add,e.native.stackMap _ (by omega)]
    have hit := offset_in e.stackValid (inside_offset e.stackValid (d := 0) (w := 160)
      (by change 0+160 ≤ 160;decide) (by decide)) (show 112+j < 160 by omega)
    simpa [Layout.frame,plus] using hit
  refine ⟨v57,(((((((((((run46.append run47).append run48).append run49).append run50).append run51).append run52).append run53).append run54).append run55).append run56).append run57),f57,r9_57,r18_57,r19_57,r20_57,h.hit,
    r10_57,r11_57,?_,?_,_,fields.update h.log h.room res.2.payload put55⟩
  · have a : read v57 (c.physical src) = read u (c.physical src) := by
      simpa [plus] using data 0 (by decide)
    have b : read v57 (c.physical (src+1#64)) = read u (c.physical (src+1#64)) := data 1 (by decide)
    change (mappedBytes (c.snapshot v57) src 2).zeroExtend 64 = _
    simp only [mappedBytes,Layout.snapshot,a,b]
    exact res.2.header
  · intro j hj hi
    exact (data j (Nat.lt_of_lt_of_le hi (shortSource _))).trans (res.2.source j hj hi)

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
