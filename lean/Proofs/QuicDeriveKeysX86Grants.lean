import Proofs.QuicDeriveKeysX86Resident
import Proofs.QuicExpandLabelX86Equal
namespace Quic.DeriveKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Part} {done : List UInt8}

theorem outputPart (e : Entry base s) (h : within (atByte s.regs.rsi k.start) k.length a) :
    within s.regs.rsi 48 a := by
  have fit : s.regs.rsi.toNat + 48 ≤ 2^64 := e.inputs.output.bound
  have start : k.start < 48 := by cases k <;> decide
  have stop : k.start + k.length ≤ 48 := by cases k <;> decide
  unfold within at *
  rw [pos fit start] at h
  omega

theorem Ready.entry (r : Ready base s t k done) (e : Entry base s) (g : Grants os base s)
    (atPos : done.length = k.start) : Quic.ExpandLabel.X86_64.Entry os (expandPC base) t := by
  have b := g.loaded t.mem (r.cell e (by rw [atPos]; cases k <;> decide))
  have lo : t.regs.rsp.toNat = s.regs.rsp.toNat-96 := by
    rw [r.sp];exact slotNat e (by decide)
  have room := e.stackLower
  have upper := e.stackUpper
  have src : t.regs.rdi = s.regs.rdi := congrArg Quic.ExpandLabel.Args.secret r.params
  have label : t.regs.rsi = atByte (base+4230) k.literal := congrArg Quic.ExpandLabel.Args.label r.params
  have sz : t.regs.rdx = BitVec.ofNat 64 k.label.length := congrArg Quic.ExpandLabel.Args.labelLen r.params
  have cnt : t.regs.r8 = 0 := congrArg Quic.ExpandLabel.Args.contextLen r.params
  have use {a : Val} (c : Quic.DeriveKeys.X86_64.clear s a) : Quic.ExpandLabel.X86_64.free t a := by
    refine ⟨?_,by rw [r.addr,r.len];exact fun d => c.2 (outputPart e d)⟩
    have sep := c.1
    unfold stackFree outside at sep
    unfold Quic.ExpandLabel.X86_64.stackFree outside
    omega
  refine ⟨r.pc,r.live,r.df,b.extent,b.code,fun i hi => use (b.codeSeparate i hi),b.codeValid,
    ?_,by omega,by omega,?_,?_,?_,?_,?_,?_,b.copyEnd,b.copyLoaded,
    fun i hi => ⟨use (b.copySeparate i hi).1,(b.copySeparate i hi).2⟩,
    fun x hx i hi => use (b.bodiesFree x hx i hi),fun i hi => use (b.shaFree i hi),b.crypto⟩
  · rw [r.ret]
    cases k
    · exact e.codeValid 55 (by decide)
    · exact e.codeValid 90 (by decide)
    · exact e.codeValid 132 (by decide)
  · rw [r.low];exact g.area
  · rw [r.low,r.params];exact e.inputs.narrow (by decide) k
  · rw [src];exact g.secret
  · rw [label,sz,show (BitVec.ofNat 64 k.label.length).toNat = k.label.length by cases k <;> decide]
    exact g.label k
  · rw [cnt]; simp
  · rw [r.addr,r.len]
    intro i hi
    have stop : k.start + k.length ≤ 48 := by cases k <;> decide
    rw [Quic.HkdfExtract.plus]
    exact g.dst _ (by omega)

theorem Ready.visible (r : Ready base s t k done) {x y : Cpu} {other}
    (q : Ready base x y k other) (pub : Public s x) :
    Quic.ExpandLabel.X86_64.Public t y := by
  unfold Quic.ExpandLabel.X86_64.Public
  rw [r.sp,q.sp,r.params,q.params,r.ret,q.ret,spillAddress,spillAddress,pub.1,pointers,pointers,pub.2.1,pub.2.2.1]
  exact ⟨rfl,rfl,rfl⟩

def next (base : Val) (s : Cpu) (done : List UInt8) (k : Part) :=
  done ++ derive (secret (pointers base s) s.mem.read) k

end Quic.DeriveKeys.X86_64
