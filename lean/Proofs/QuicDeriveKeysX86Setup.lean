import Proofs.QuicDeriveKeysX86Stage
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

def keyLog (base sp : Val) : List Event :=
  [⟨base+10,4,[]⟩,⟨base+14,3,[]⟩,⟨base+17,3,[]⟩,⟨base+20,3,[]⟩,⟨base+23,7,[]⟩,⟨base+30,5,[]⟩,⟨base+35,2,[]⟩,⟨base+37,3,[]⟩,⟨base+40,6,[]⟩,⟨base+46,4,[]⟩,⟨base+50,5,[(.write,sp-88-8,8)]⟩ ]

theorem keyPath (e : Entry base s) :
    ∃ u, Path base (afterPush .currentUnix s 6) (keyLog base s.regs.rsp) u ∧ Ready base s u .key [] := by
  have code := (start e).image e (by decide)
  let v10 := (afterPush .currentUnix s 6)
  obtain ⟨v20,p10,pc20,mem20,live20,df20,rsp20,rbx20,rbp20⟩ :=
    stage10 (s:=s) (t:=v10) code (congrArg (· + 10) e.pc) e.running e.forward rfl rfl rfl
  have same20 : v20.mem = v10.mem := mem20
  have code20 : readsImage v20.mem.read base x86Image := by rw [same20];exact code
  obtain ⟨v35,p20,pc35,mem35,live35,df35,rsp35,rbx35,rbp35,rdi35,rsi35,rdx35⟩ :=
    stage20 (s:=s) (t:=v20) code20 pc20 live20 df20 rsp20 rbx20 rbp20
  have same35 : v35.mem = v10.mem := mem35.trans same20
  have code35 : readsImage v35.mem.read base x86Image := by rw [same35];exact code
  obtain ⟨v40,p35,pc40,mem40,live40,df40,rsp40,rbx40,rbp40,rdi40,rsi40,rdx40,rcx40,r840⟩ :=
    stage35 (s:=s) (t:=v35) code35 pc35 live35 df35 rsp35 rbx35 rbp35 rdi35 rsi35 rdx35
  have same40 : v40.mem = v10.mem := mem40.trans same35
  have code40 : readsImage v40.mem.read base x86Image := by rw [same40];exact code
  obtain ⟨v50,p40,pc50,mem50,live50,df50,rsp50,rbx50,rbp50,rdi50,rsi50,rdx50,rcx50,r850,r950,r1050⟩ :=
    stage40 (s:=s) (t:=v40) code40 pc40 live40 df40 rsp40 rbx40 rbp40 rdi40 rsi40 rdx40 rcx40 r840
  have same50 : v50.mem = v10.mem := mem50.trans same40
  have code50 : readsImage v50.mem.read base x86Image := by rw [same50];exact code
  have push : v50.regs.rsp - 8 = spillAddress s 12 := by rw [rsp50,BitVec.sub_sub];rfl
  let out := {v50 with regs := {v50.regs with rsp := spillAddress s 12}, rip := expandPC base, mem := v50.mem.writeSize .q (spillAddress s 12) (base+55)}
  have call : step ⟨.call (.rel (-599)),5⟩ v50 = out := by
    have link : v50.rip+5#64 = base+55 := by rw [pc50,BitVec.add_assoc];rfl
    have target : v50.rip+5#64+(-599) = expandPC base := by
      rw [link,expandPC];bv_omega
    rw [call_effect v50 (-599) live50 (by rw [target];exact e.expandValid),target,link]
    change {v50 with regs := {v50.regs with rsp := v50.regs.rsp - 8}, rip := expandPC base, mem := v50.mem.writeSize .q (v50.regs.rsp - 8) (base+55)} = _
    rw [push]
  have p50 := one (s:=v50) (off:=50) code50 (by decide +kernel) pc50 live50 dec50 call
  unfold observe at p50
  rw [pc50,rsp50] at p50
  have res : Resident base s out [] :=
    (start e).push e (base+55) (by decide) (by simp only [out,same50] <;> rfl) live50 df50
  refine ⟨out,p10.trans (p20.trans (p35.trans (p40.trans (p50)))),
    res,⟨rbx50,rbp50⟩,rfl,rfl,read_write_word v50.mem (spillAddress s 12) (base+55),?_⟩
  change Quic.ExpandLabel.X86_64.pointers v50 = _
  unfold Quic.ExpandLabel.X86_64.pointers
  rw [rdi50,rsi50,rdx50,rcx50,r850,r950,r1050]
  unfold args pointers atByte
  simp [Part.literal,Part.start,BitVec.add_assoc]
  all_goals decide

def ivLog (base sp : Val) : List Event :=
  [⟨base+55,3,[]⟩,⟨base+58,7,[]⟩,⟨base+65,5,[]⟩,⟨base+70,2,[]⟩,⟨base+72,3,[]⟩,⟨base+75,6,[]⟩,⟨base+81,4,[]⟩,⟨base+85,5,[(.write,sp-88-8,8)]⟩ ]

theorem ivPath (e : Entry base s) (r : Resident base s t done) (hold : Held s t)
    (loc : t.rip = base+55) (stack : t.regs.rsp = s.regs.rsp-88) (len : done.length ≤ 48) :
    ∃ u, Path base t (ivLog base s.regs.rsp) u ∧ Ready base s u .iv done := by
  have code := r.image e len
  obtain ⟨v70,p55,pc70,mem70,live70,df70,rsp70,rbx70,rbp70,rdi70,rsi70,rdx70⟩ :=
    stage55 (s:=s) (t:=t) code loc r.live r.df stack hold.src hold.dst
  have same70 : v70.mem = t.mem := mem70
  have code70 : readsImage v70.mem.read base x86Image := by rw [same70];exact code
  obtain ⟨v75,p70,pc75,mem75,live75,df75,rsp75,rbx75,rbp75,rdi75,rsi75,rdx75,rcx75,r875⟩ :=
    stage70 (s:=s) (t:=v70) code70 pc70 live70 df70 rsp70 rbx70 rbp70 rdi70 rsi70 rdx70
  have same75 : v75.mem = t.mem := mem75.trans same70
  have code75 : readsImage v75.mem.read base x86Image := by rw [same75];exact code
  obtain ⟨v85,p75,pc85,mem85,live85,df85,rsp85,rbx85,rbp85,rdi85,rsi85,rdx85,rcx85,r885,r985,r1085⟩ :=
    stage75 (s:=s) (t:=v75) code75 pc75 live75 df75 rsp75 rbx75 rbp75 rdi75 rsi75 rdx75 rcx75 r875
  have same85 : v85.mem = t.mem := mem85.trans same75
  have code85 : readsImage v85.mem.read base x86Image := by rw [same85];exact code
  have push : v85.regs.rsp - 8 = spillAddress s 12 := by rw [rsp85,BitVec.sub_sub];rfl
  let out := {v85 with regs := {v85.regs with rsp := spillAddress s 12}, rip := expandPC base, mem := v85.mem.writeSize .q (spillAddress s 12) (base+90)}
  have call : step ⟨.call (.rel (-634)),5⟩ v85 = out := by
    have link : v85.rip+5#64 = base+90 := by rw [pc85,BitVec.add_assoc];rfl
    have target : v85.rip+5#64+(-634) = expandPC base := by
      rw [link,expandPC];bv_omega
    rw [call_effect v85 (-634) live85 (by rw [target];exact e.expandValid),target,link]
    change {v85 with regs := {v85.regs with rsp := v85.regs.rsp - 8}, rip := expandPC base, mem := v85.mem.writeSize .q (v85.regs.rsp - 8) (base+90)} = _
    rw [push]
  have p85 := one (s:=v85) (off:=85) code85 (by decide +kernel) pc85 live85 dec85 call
  unfold observe at p85
  rw [pc85,rsp85] at p85
  have res : Resident base s out done :=
    r.push e (base+90) len (by simp only [out,same85] <;> rfl) live85 df85
  refine ⟨out,p55.trans (p70.trans (p75.trans (p85))),
    res,⟨rbx85,rbp85⟩,rfl,rfl,read_write_word v85.mem (spillAddress s 12) (base+90),?_⟩
  change Quic.ExpandLabel.X86_64.pointers v85 = _
  unfold Quic.ExpandLabel.X86_64.pointers
  rw [rdi85,rsi85,rdx85,rcx85,r885,r985,r1085]
  unfold args pointers atByte
  simp [Part.literal,Part.start,BitVec.add_assoc]
  all_goals decide

def hpLog (base sp : Val) : List Event :=
  [⟨base+97,3,[]⟩,⟨base+100,7,[]⟩,⟨base+107,5,[]⟩,⟨base+112,2,[]⟩,⟨base+114,3,[]⟩,⟨base+117,6,[]⟩,⟨base+123,4,[]⟩,⟨base+127,5,[(.write,sp-88-8,8)]⟩ ]

theorem hpPath (e : Entry base s) (r : Resident base s t done) (hold : Held s t)
    (loc : t.rip = base+97) (stack : t.regs.rsp = s.regs.rsp-88) (len : done.length ≤ 48) :
    ∃ u, Path base t (hpLog base s.regs.rsp) u ∧ Ready base s u .hp done := by
  have code := r.image e len
  obtain ⟨v112,p97,pc112,mem112,live112,df112,rsp112,rbx112,rbp112,rdi112,rsi112,rdx112⟩ :=
    stage97 (s:=s) (t:=t) code loc r.live r.df stack hold.src hold.dst
  have same112 : v112.mem = t.mem := mem112
  have code112 : readsImage v112.mem.read base x86Image := by rw [same112];exact code
  obtain ⟨v117,p112,pc117,mem117,live117,df117,rsp117,rbx117,rbp117,rdi117,rsi117,rdx117,rcx117,r8117⟩ :=
    stage112 (s:=s) (t:=v112) code112 pc112 live112 df112 rsp112 rbx112 rbp112 rdi112 rsi112 rdx112
  have same117 : v117.mem = t.mem := mem117.trans same112
  have code117 : readsImage v117.mem.read base x86Image := by rw [same117];exact code
  obtain ⟨v127,p117,pc127,mem127,live127,df127,rsp127,rbx127,rbp127,rdi127,rsi127,rdx127,rcx127,r8127,r9127,r10127⟩ :=
    stage117 (s:=s) (t:=v117) code117 pc117 live117 df117 rsp117 rbx117 rbp117 rdi117 rsi117 rdx117 rcx117 r8117
  have same127 : v127.mem = t.mem := mem127.trans same117
  have code127 : readsImage v127.mem.read base x86Image := by rw [same127];exact code
  have push : v127.regs.rsp - 8 = spillAddress s 12 := by rw [rsp127,BitVec.sub_sub];rfl
  let out := {v127 with regs := {v127.regs with rsp := spillAddress s 12}, rip := expandPC base, mem := v127.mem.writeSize .q (spillAddress s 12) (base+132)}
  have call : step ⟨.call (.rel (-676)),5⟩ v127 = out := by
    have link : v127.rip+5#64 = base+132 := by rw [pc127,BitVec.add_assoc];rfl
    have target : v127.rip+5#64+(-676) = expandPC base := by
      rw [link,expandPC];bv_omega
    rw [call_effect v127 (-676) live127 (by rw [target];exact e.expandValid),target,link]
    change {v127 with regs := {v127.regs with rsp := v127.regs.rsp - 8}, rip := expandPC base, mem := v127.mem.writeSize .q (v127.regs.rsp - 8) (base+132)} = _
    rw [push]
  have p127 := one (s:=v127) (off:=127) code127 (by decide +kernel) pc127 live127 dec127 call
  unfold observe at p127
  rw [pc127,rsp127] at p127
  have res : Resident base s out done :=
    r.push e (base+132) len (by simp only [out,same127] <;> rfl) live127 df127
  refine ⟨out,p97.trans (p112.trans (p117.trans (p127))),
    res,⟨rbx127,rbp127⟩,rfl,rfl,read_write_word v127.mem (spillAddress s 12) (base+132),?_⟩
  change Quic.ExpandLabel.X86_64.pointers v127 = _
  unfold Quic.ExpandLabel.X86_64.pointers
  rw [rdi127,rsi127,rdx127,rcx127,r8127,r9127,r10127]
  unfold args pointers atByte
  simp [Part.literal,Part.start,BitVec.add_assoc]
  all_goals decide

end Quic.DeriveKeys.X86_64
