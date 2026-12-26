// Enumerate four-run words in lexicographic order. No counting formula is used.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
struct Visit {
    int n;
    std::array<int, 15> w{},p{},pos{};
    std::array<long long, 15> count{},need{};
    void visit(int at) {
        if (at<n) {
            for (int r=1; r<=4; ++r) {
                if (at>0 && r==w[at-1]) continue;
                w[at]=r;
                visit(at+1);
            }
            return;
        }
        int k=0;
        for (int r=1; r<=4; ++r) {
            int start=k;
            for(int v=0; v<n; ++v) if(w[v]==r) p[k++]=v;
            if (start==k || (start && p[start-1] < p[start])) return;
        }
        assert(k==n);
        for (int i=0; i<n; ++i) {
            int lo=p[i],hi=p[i];
            for (int j=i+1; j<n && j-i<n-1; ++j) {
                lo=std::min(lo,p[j]); hi=std::max(hi,p[j]);
                if(hi-lo==j-i) return;
            }
            pos[p[i]]=i;
        }
        int d=0, e=0, f=0;
        for (int i=1; i<n; ++i) {
            d+=p[i-1]>p[i]; e+=pos[i-1]>pos[i]; f+=w[i-1]>w[i];
        }
        assert(d==3 && e==f);
        if(count[e]++<need[e]) {
            std::cout<<e<<' ';
            for(int i=0; i<n; ++i) std::cout<<w[i];
            std::cout<<'\n';
        }
    }
};
int main() {
    std::ios::sync_with_stdio(false);
    int n;
    while (std::cin>>n) {
        assert(n>=4 && n<=14);
        Visit v{n};
        for(int i=0;i<n;++i) if(!(std::cin>>v.need[i]) || v.need[i]<0) return 2;
        v.visit(0);
        std::cout<<"summary";
        for(int i=0;i<n;++i) std::cout<<' '<<v.count[i];
        std::cout<<'\n';
    }
}
