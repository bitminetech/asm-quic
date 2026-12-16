import Proofs.QuicDiscardSpaceWord
import Proofs.QuicDiscardSpaceRISCV64Already
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



structure RecordsStart (a : Invocation) (s : RAMMachine) : Prop extends Launched a .records s where
  base : HasWord s 25 (buffers a).state
  connPtr : HasWord s 9 (connection a)
  ptr : HasWord s 19 (pn a)
  state : HasWord s 10 (buffers a).state
  request : HasWord s 11 (buffers a).request
  marked : View (buffers a) (arena a s) (mark (arena a a.initial) (req a))

def markTrace (p : Buffers) (v : Address) : List Event :=
  [event p 62,event p 64 [(.write,v,8)],event p 68,event p 70]

theorem records_start (e : Loaded l a)
    (h : Pointed a s 62) :
    ∃ t, Steps (buffers a).entry (markTrace (buffers a) (pn a) ++ [callEvent (buffers a) .records]) s t ∧
      RecordsStart a t := by
  let p := buffers a

  have base := buffer_entry e
  have pc : At (a := a) l s 62 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have set := one_addi (src := 0) (dst := 5) e pc (by decide) (by decide) (by decide)
    0 rfl 4 rfl
  let u := regStep l.actualEntry 62 s 5 4
  have cu : At (a := a) l u 64 := set.2
  have ptr : HasWord u 19 (pn a) := regStep_keeps h.ptr (by decide) (by decide) (by decide)
  have scope : canWrite p (pn a) 8 :=
    ⟨by decide,(flag_field a).aligned e.geometry,.inl ((flag_field a).area e.geometry)⟩
  have store := one_store8 (base := 19) (src := 5) e cu (by decide) (by decide) (by decide)
    (pn a) 4 (pn a) ptr (word_set (by decide) _) 0 rfl (by change pn a + 0 = _;simp) scope scope.2.1
  let v := storeStep l.actualEntry 64 u (a.physical (pn a)) 8 (4#64)
  have cv : At (a := a) l v 68 := store.2
  have mem : bytes a v = written (bytes a s) (pn a) 4 :=
    storeBytes (s := u) (v := pn a) e ((flag_field a).valid e.geometry) scope 64 4 rfl
  have sp : HasWord v 2 (frame p) :=
    store_keeps (regStep_keeps h.sp (by decide) (by decide) (by decide)) (by decide) (by decide)
  obtain ⟨c,view⟩ := Control.store h.toControl e h.view (flag_field a) 4 mem sp cv.frame
  rw [mark_bytes] at view
  have st : HasWord v 25 p.state :=
    store_keeps (regStep_keeps h.base (by decide) (by decide) (by decide)) (by decide) (by decide)
  have arg : HasWord v 18 p.request :=
    store_keeps (regStep_keeps h.request (by decide) (by decide) (by decide)) (by decide) (by decide)
  have conn : HasWord v 9 (connection a) :=
    store_keeps (regStep_keeps h.connPtr (by decide) (by decide) (by decide)) (by decide) (by decide)
  have field : HasWord v 19 (pn a) := store_keeps ptr (by decide) (by decide)
  have firstMove := move_reg (src := 25) (dst := 10) e cv (by decide) (by decide) (by decide)
    p.state st rfl
  let w := regStep l.actualEntry 68 v 10 p.state
  have cw : At (a := a) l w 70 := firstMove.2
  have secondMove := move_reg (src := 18) (dst := 11) e cw (by decide) (by decide) (by decide)
    p.request (regStep_keeps arg (by decide) (by decide) (by decide)) rfl
  let t := regStep l.actualEntry 70 w 11 p.request
  have ct : Control a t := ⟨regStep_keeps (regStep_keeps (sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    secondMove.2.frame,c.saved,c.writes⟩
  have atCall : AtSite a t (callOffset .records) := by unfold AtSite;rw [base];exact secondMove.2.pc
  obtain ⟨call,entered,stack⟩ := launch_site e ct .records atCall
    h.scratch.regStep.storeStep.regStep.regStep
  have run : Steps p.entry (markTrace p (pn a)) s t := by
    have loc : u.regs.get? .x19 = some (pn a) := ptr
    unfold markTrace event
    rw [show p.entry = l.actualEntry from base]
    simpa only [observe,reg,loc,Option.getD_some,List.cons_append,List.nil_append] using
      set.1.append (store.1.append (firstMove.1.append secondMove.1))
  have state : HasWord w 10 p.state := word_set (by decide) _
  refine ⟨_,run.append call,entered,?_,?_,?_,?_,?_,stack.trans view⟩
  · exact launch_word p .records (regStep_keeps (regStep_keeps (st) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .records (regStep_keeps (regStep_keeps (conn) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .records (regStep_keeps (regStep_keeps (field) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .records (regStep_keeps (state) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .records (word_set (by decide) _) (by decide) (by decide) (by decide)

end Quic.DiscardSpace.Machine.RISCV64
